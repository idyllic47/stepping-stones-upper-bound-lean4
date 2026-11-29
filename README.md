# Asymptotic Upper Bound Below $57.82n$ for the Stepping Stones Problem

**idyllic47 · November 29, 2026**  
[Preliminary paper (PDF)](paper/stepping_stones.pdf) · [LaTeX source](paper/stepping_stones.tex) · [Lean library](SteppingStones.lean) · [Repository URL](https://github.com/idyllic47/stepping-stones-upper-bound-lean4)

In the **Stepping Stones** problem (OEIS A337663), $n$ stones of value $1$ are placed on $\mathbb{Z}^2$, and labels $v = 2, 3, \ldots, K$ are placed sequentially on empty cells whose eight Moore neighbors sum to $v$. Let $a(n)$ denote the maximum achievable label $K$ from $n$ initial stones.

Excluding finite game-tree search and prefix enumeration, this standalone Lean 4.36.0 package establishes the weighted chamfered-octagon charging bound:

$$
2639\,a(n) \le 152576\,n + 15171584 \qquad (n \ge 1),
$$

giving $\limsup_{n\to\infty} a(n)/n \le \frac{152576}{2639} \approx 57.81584$ and $a(n) < 58n$ for all $n \ge 31218$, improving Waldmann's published $79n + C$ upper bound. It also proves the two-scale square bound ($\approx 75.81036n$), the six-scale square bound ($\approx 70.80212n$), and an unconditional $70.5n$ barrier showing that worst-tier square charging cannot descend below $70.5$.

### Lean-verified results

| Result | Module | Main declarations |
|---|---|---|
| Dual-scale chamfered-octagon bound $2639K \le 152576n + 15171584$ | [Octagonal](SteppingStones/Octagonal.lean) | `Octagonal.octagonal_upper`, `Octagonal.asymptotic_octagonal`, `Octagonal.below_fifty_eight` |
| Six-scale square bound ($\approx 70.80212n$) and $70.5n$ square barrier | [Multiscale](SteppingStones/Multiscale.lean) | `Multiscale.six_scale_upper`, `Multiscale.mixture_barrier` |
| Two-scale square bound ($\approx 75.81036n$) and Gerbicz $714n$ bound | [Core](SteppingStones/Core.lean) | `two_scale_upper`, `linear_upper_bound`, `linear_upper_explicit` |
| Symmetries, half-parent lemma, component bound, $a(1)=1$, $n\le 7$ witnesses | Core | `achievable_translate`, `achievable_d4`, `half_parent`, `component_seed_bound`, `exact_a1`, `witness_n1`..`witness_n7` |

### Reproduction

Run the following commands in PowerShell from the repository root (`leanprover/lean4:v4.36.0`, bundled `Std` only):

```powershell
$env:PATH = "$env:USERPROFILE\.elan\toolchains\leanprover--lean4---v4.36.0\bin;$env:USERPROFILE\.elan\bin;$env:PATH"
lake build
if ($LASTEXITCODE) { throw 'Build failed' }
foreach ($m in 'SteppingStones.Core','SteppingStones.Multiscale','SteppingStones.Octagonal','SteppingStones') {
    lake env leanchecker --fresh $m
    if ($LASTEXITCODE) { throw "Kernel check failed for $m" }
}
rg -n '\b(sorry|admit|axiom|unsafe|partial|native_decide|ofReduceBool)\b' SteppingStones SteppingStones.lean
if ($LASTEXITCODE -ne 1) { throw 'Expected zero matches' }
foreach ($pass in 1,2) {
    pdflatex -interaction=nonstopmode -halt-on-error -output-directory=paper paper/stepping_stones.tex
    if ($LASTEXITCODE) { throw "Paper build failed on pass $pass" }
}
```

All builds and kernel checks pass using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Manuscript preparation and packaging were AI-assisted. Released under the [MIT License](LICENSE).

## 中文说明

在阶梯石问题（OEIS A337663）中，在整数格点 $\mathbb{Z}^2$ 上放置 $n$ 颗初始值为 $1$ 的石子，并按次序在八邻格数值之和恰好等于 $v$ 的空格放置编号 $v=2,3,\ldots,K$。记 $n$ 颗初始石子能达到的最大末标签为 $a(n)$。本仓库排除所有机械枚举与有限搜索树，仅收录 Lean 4.36.0 形式化的一般渐近上界与理论障碍：

- **八边形切角双尺度加权记费界**：对全部正整数 $n$ 证明 $2639a(n)\le 152576n+15171584$，即渐近系数上界 $\le 152576/2639\approx 57.81584$，且对一切 $n\ge31218$ 有 $a(n)<58n$，较已公开的 $79n+C$ 上界降低超过 $21n$。
- **方形多尺度记费与 $70.5$ 下界障碍**：证明两半径（约 $75.81036n$）和六半径（约 $70.80212n$）方形覆盖上界，并证明在此类最坏分层方形记费公式下斜率恒至少为 $70.5$，阐明必须引入切角八边形才能突破 $70.5$。
- **基础几何与对称性**：形式化平移与 $D_4$ 对称不变性、半值前驱引理、连通分量起子数下界及 $n=1$ 至 $7$ 的显式见证。
