-- Prove2me | Theorems.hex_5d.hex_aa.Thm_ChvatalOneHard398_SAT_latticeFormula_polyTime
-- name    : ChvatalOneHard398.SAT.latticeFormula_polyTime
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:00:32.807183+00:00
-- url     : https://prove2.me/theorems/5daa6fdb-c0a8-5b2e-ac7e-7e7bbd09b8b3
-- title:
--   The formulas $F(p,h,H,D,t)$ are computable in polynomial time
-- statement:
--   The map $(p,h,H,D,t)\mapsto F(p,h,H,D,t)$ of Proposition 16, which builds the residue formulation $X(p,h,H,D,t+(2^{h-1}-1)\mathbf 1)$ and converts it into a formula with clauses of at most three literals (Lemma 18), is computable in polynomial time.
--
--   The input is encoded with the dimensions $m,m'$, the moduli $p_1,\dots,p_s$ and $h$ in unary and with $D$, $H$ and $t$ in binary; the output formula is encoded with its number of variables in binary and its clauses as lists of literals. Thus the running time is polynomial in $m$, $m'$, $\sum_j p_j$, $h$, $\log D$ and the encoding size of $t$, as stated in Proposition 16.
--
--   This is the construction-time part of Proposition 16; the remaining parts of the proposition concern the properties of the constructed formula.
-- source:
--   Alberto Del Pia, 0/1 integer programming over polytopes of Chvátal rank one is as hard as lattice problems, STOC 2027 submission #398, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/398.pdf, Proposition 16, p. 18 (construction time); proof p. 25 and Lemma 21(c), p. 23

import Mathlib
import Definitions.hex_93.hex_a7.Def_ChvatalOneHard398_SAT_Encoding

namespace ChvatalOneHard398.SAT

theorem latticeFormula_polyTime : PolyTime encParams encFormula latticeFormula := by sorry

end ChvatalOneHard398.SAT
