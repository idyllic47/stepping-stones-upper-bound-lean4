PDFLATEX ?= pdflatex
FLAGS = -interaction=nonstopmode -halt-on-error

.PHONY: all clean
all: stepping_stones.pdf

stepping_stones.pdf: stepping_stones.tex
	$(PDFLATEX) $(FLAGS) $<
	$(PDFLATEX) $(FLAGS) $<

clean:
	$(RM) stepping_stones.aux stepping_stones.log stepping_stones.out stepping_stones.toc stepping_stones.fls stepping_stones.fdb_latexmk stepping_stones.synctex.gz
