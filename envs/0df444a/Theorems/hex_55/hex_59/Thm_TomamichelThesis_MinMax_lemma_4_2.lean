-- Prove2me | Theorems.hex_55.hex_59.Thm_TomamichelThesis_MinMax_lemma_4_2
-- name    : TomamichelThesis.MinMax.lemma_4_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:32:50.203833+00:00
-- url     : https://prove2.me/theorems/5559a28f-06a7-533f-94c7-558cf806bfa6
-- title:
--   Lemma 4.2 — $\frac1{d^*_A}\operatorname{tr}\{K\}_+\le\Phi(K)\le\min\{d^*_A,d^*_B\}\operatorname{tr}\{K\}_+$
-- statement:
--   Let $K$ be Hermitian on $\mathcal H_{AB}$, $d^*_A=\operatorname{rank}\operatorname{tr}_B\{K\}_+\le d_A$ and $d^*_B=\operatorname{rank}\operatorname{tr}_A\{K\}_+\le d_B$. Then
--   $$\frac1{d^*_A}\operatorname{tr}\{K\}_+\le\Phi(K)\le\min\{d^*_A,d^*_B\}\operatorname{tr}\{K\}_+.$$
--
--   Differences from the source:
--   - encoding: $\frac1{d^*_A}\operatorname{tr}\{K\}_+$ when $d^*_A=0$ (i.e. $K\le0$) → `(1 / 0) * 0 = 0`; reason: if $d^*_A=0$ then $\{K\}_+=0$, so the left side is $0$ under any reading; Lean's $1/0=0$ changes no instance
--   - encoding: finite-dimensional Hilbert spaces $\mathcal H_A,\mathcal H_B$ and operators on them → `Matrix a a ℂ` for finite index types, bipartite index `a × b` (Kronecker order), partial traces `WildeQIT.partialTraceRight`/`partialTraceLeft`, operator inequality $X\le Y$ as `(Y - X).PosSemidef`; reason: Lean convention; same instances
--   - encoding: $\Phi(K)=\min\{\operatorname{tr}\sigma_B:\sigma_B\ge0,\ 1_A\otimes\sigma_B\ge K\}$ → `Phi K` = real `sInf` of the feasible values; reason: for Hermitian $K$ the feasible set is nonempty and bounded below by 0 and the minimum is attained, so the infimum is the thesis's minimum; every statement takes $K$ Hermitian
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Lemma 4.2, p. 66

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_dd.hex_1e.Def_TomamichelThesis_MinMax_Operators
import Definitions.hex_eb.hex_e4.Def_TomamichelThesis_MinMax_Entropies

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.MinMax

variable {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]

/-- **Lemma 4.2**, arXiv:1203.2142v2, p. 66. For Hermitian `K ∈ H(H_AB)` with
`d*_A = rank tr_B{K}₊` and `d*_B = rank tr_A{K}₊`:
`(1/d*_A) tr{K}₊ ≤ Φ(K) ≤ min{d*_A, d*_B} tr{K}₊`. -/
theorem lemma_4_2 (K : Matrix (a × b) (a × b) ℂ) (hK : K.IsHermitian) :
    (1 / ((WildeQIT.partialTraceRight (posPart K)).rank : ℝ)) * (posPart K).trace.re ≤ Phi K ∧
    Phi K ≤ ((min (WildeQIT.partialTraceRight (posPart K)).rank
        (WildeQIT.partialTraceLeft (posPart K)).rank : ℕ) : ℝ) * (posPart K).trace.re := by sorry

end TomamichelThesis.MinMax
