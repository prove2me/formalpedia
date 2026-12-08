-- Prove2me | Theorems.hex_69.hex_d4.Thm_JencovaRuskai_eq_69
-- name    : JencovaRuskai.eq_69
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:16.77733+00:00
-- url     : https://prove2.me/theorems/69d43f16-5c0d-58de-9cc3-d628dc27c9b6
-- title:
--   Eq. (69): the Carlen-Lieb triple Minkowski inequality for $q=1$, with its equality conditions
-- statement:
--   Let $A_{123}$ be positive semidefinite on $\mathcal H_1\otimes\mathcal H_2\otimes\mathcal H_3$. Then
--   $$\operatorname{Tr}_3\big[\operatorname{Tr}_2(\operatorname{Tr}_1A_{123})^p\big]^{1/p}\le\operatorname{Tr}_3\operatorname{Tr}_1\big(\operatorname{Tr}_2A_{123}^p\big)^{1/p}\quad(1<p\le2),$$
--   the reverse inequality holds for $0<p<1$, and for $p\in(0,1)\cup(1,2)$ equality holds if and only if the conditions of Corollary 13 hold with the roles of $\mathcal H_2$ and $\mathcal H_3$ exchanged (as in (68a)-(68b)): $\mathcal H_3=\bigoplus_\nu\mathcal H^L_\nu\otimes\mathcal H^R_\nu$ and $A_{132}=\bigoplus_\nu A^L_\nu\otimes A^R_\nu$ with $A^L_\nu\ge0$ on $\mathcal H_1\otimes\mathcal H^L_\nu$, $A^R_\nu\ge0$ on $\mathcal H^R_\nu\otimes\mathcal H_2$. At $p=2$ these conditions imply equality.
--
--   Differences from the source:
--   - reading: "the conditions for equality are again independent of p and identical to those for equality in SSA" (no range) → the equality characterization for p ∈ (0, 1) ∪ (1, 2) and, at p = 2, the implication structure ⇒ equality; reason: (69) is printed for 1 < p ≤ 2 and, reversed, for 0 < p < 1, so the equality sentence refers to equality in (69) on that range; p = 1 is outside it (there both sides equal Tr A_123 and the inequality is not claimed)
--   - reading: the equality sentence at p = 2 → only the direction "Corollary 13 structure (roles of H_2, H_3 exchanged) ⇒ equality" is stated at p = 2; reason: the paper restricts its equality theory to p ∈ (0, 2) (p. 7: "we will henceforth concentrate on p ∈ (0, 2)") and the sentence derives the equality conditions from Theorem 17, whose equality statement covers p < 2 only ((66a) on (0, 2), (66c) on [1, 2)), so the equality claim is read on p ∈ (0, 2); the stated direction holds by direct computation for every p > 0 (both sides equal Σ_ν Tr A^L_ν · Tr (Tr_2 (A^R_ν)^p)^{1/p}); whether equality at p = 2 forces the structure is outside that range, not settled by the source, and noted in MODERATION_NOTES.md
--   - reading: A_123 unqualified → positive semidefinite; reason: the paper's > 0 is semidefinite (Carlen-Lieb consider A_12 > 0 in this sense, p. 2)
--   - encoding: Tr_3 Tr_1 (Tr_2 A_123^p)^{1/p} and Tr_3[Tr_2(Tr_1 A_123)^p]^{1/p} → traces of mpow of ptrMid (mpow A p) and of partialTraceLeft (mpow (partialTraceLeft A) p); reason: the same partial traces in the m × (n × k) index convention
--   - encoding: M_d (and H_1, H_2, H_3) of dimension ≥ 1 → Matrix n n ℂ over a nonempty finite index type (`[Nonempty n]`); reason: n ≃ Fin d; the same matrices
--   - encoding: H_1 ⊗ H_2 (⊗ H_3), partial traces Tr_1, Tr_2, Tr_3, X ⊗ I → matrices indexed by m × n and m × (n × k), the published WildeQIT.partialTraceLeft / partialTraceRight, ptr3, ptrMid, Kronecker ⊗ₖ; reason: a fixed basis convention; the subscripts name the remaining systems exactly as in the paper
--   - encoding: traces of products such as Tr K*A^pKB^{1−p}, Tr KK*A log A (real numbers) → the real part of Matrix.trace; reason: on the stated domain these traces are real, so taking the real part changes no value
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Eq. (69) (Carlen-Lieb triple Minkowski inequality, q = 1), p. 21

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_e3.hex_1b.Def_JencovaRuskai_MatrixCalculus
import Definitions.hex_05.hex_2f.Def_JencovaRuskai_PartialTrace
import Definitions.hex_a0.hex_24.Def_JencovaRuskai_BlockStructure

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker

namespace JencovaRuskai

/-- arXiv:0903.2895v4, Eq. (69), p. 21 (PDF 46): the Carlen-Lieb triple Minkowski inequality for
`q = 1`. For `A_123` positive semidefinite on `H_1 ⊗ H_2 ⊗ H_3`:
`Tr_3 [Tr_2 (Tr_1 A_123)^p]^{1/p} ≤ Tr_3 Tr_1 (Tr_2 A_123^p)^{1/p}` for `1 < p ≤ 2`, the reverse
inequality for `0 < p < 1`, for `p ∈ (0, 1) ∪ (1, 2)` equality holds if and only if the
conditions of Corollary 13 hold for the reordered matrix `A_132`, and at `p = 2` these conditions
imply equality (the decomposed system is `H_3`:
`H_3 = ⊕_ν H^L_ν ⊗ H^R_ν`, `A_132 = ⊕_ν A^L_ν ⊗ A^R_ν` with `A^L_ν ∈ B(H_1 ⊗ H^L_ν)⁺`,
`A^R_ν ∈ B(H^R_ν ⊗ H_2)⁺`). The converse at `p = 2` lies outside the paper's equality range `p ∈ (0, 2)` and is not stated. -/
theorem eq_69 {m n k : Type} [Fintype m] [DecidableEq m] [Nonempty m] [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype k] [DecidableEq k] [Nonempty k] (A : Matrix (m × (n × k)) (m × (n × k)) ℂ) (hA : A.PosSemidef) :
    (∀ p ∈ Set.Ioc (1 : ℝ) 2,
      (Matrix.trace (mpow (WildeQIT.partialTraceLeft (mpow (WildeQIT.partialTraceLeft A) p)) (1 / p))).re ≤
        (Matrix.trace (mpow (ptrMid (mpow A p)) (1 / p))).re) ∧
    (∀ p ∈ Set.Ioo (0 : ℝ) 1,
      (Matrix.trace (mpow (ptrMid (mpow A p)) (1 / p))).re ≤
        (Matrix.trace (mpow (WildeQIT.partialTraceLeft (mpow (WildeQIT.partialTraceLeft A) p)) (1 / p))).re) ∧
    (∀ p : ℝ, p ∈ Set.Ioo (0 : ℝ) 1 ∨ p ∈ Set.Ioo (1 : ℝ) 2 →
      ((Matrix.trace (mpow (WildeQIT.partialTraceLeft (mpow (WildeQIT.partialTraceLeft A) p)) (1 / p))).re =
          (Matrix.trace (mpow (ptrMid (mpow A p)) (1 / p))).re ↔
        IsMarkovBlock (swap23 A))) ∧
    (IsMarkovBlock (swap23 A) →
      (Matrix.trace (mpow (WildeQIT.partialTraceLeft (mpow (WildeQIT.partialTraceLeft A) 2)) (1 / 2))).re =
        (Matrix.trace (mpow (ptrMid (mpow A 2)) (1 / 2))).re) := by sorry

end JencovaRuskai
