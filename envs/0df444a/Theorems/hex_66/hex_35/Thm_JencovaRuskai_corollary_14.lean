-- Prove2me | Theorems.hex_66.hex_35.Thm_JencovaRuskai_corollary_14
-- name    : JencovaRuskai.corollary_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:16.547272+00:00
-- url     : https://prove2.me/theorems/66352058-ea74-55b9-8fa0-b1691af4289d
-- title:
--   Corollary 14: equality for $J_p(I,A,(\operatorname{Tr}_2A)\otimes I)$ under $A=\sum_jA_j$ iff the $D_j$-structure
-- statement:
--   Let $A_j$ ($j=1,\dots,m$) be positive semidefinite on $\mathbb C^{d_1}\otimes\mathbb C^{d_2}$, $A=\sum_jA_j$, and $p\in(0,2)$. Then
--   $$J_p(I_{12},A,(\operatorname{Tr}_2A)\otimes I_2)=\sum_jJ_p(I_{12},A_j,(\operatorname{Tr}_2A_j)\otimes I_2)\qquad(44)$$
--   if and only if there are positive semidefinite $D_j\in M_{d_1}$ with $\ker D_j=\ker\operatorname{Tr}_2A_j$, $[A_j,D_j\otimes I]=0$ and $A_j=A(D^{-1}D_j\otimes I)$, $D=\sum_jD_j$ ($D^{-1}$ the generalized inverse).
--
--   Differences from the source:
--   - reading: A_j ∈ M_{d_1} ⊗ M_{d_2} → A_j positive semidefinite; reason: J_p(I, ·, ·) is defined (Section 3.2) only on positive semidefinite pairs
--   - reading: (44) with no range of p → the equivalence for each fixed p ∈ (0, 2); reason: derived from Corollary 13 and Theorem 10 (p ∈ (0, 2))
--   - reading: D^{−1} for a positive semidefinite D → ginv D, the generalized inverse (cfc of x ↦ x⁻¹ with 0⁻¹ = 0); reason: Section 1.2, Eq. (4), p. 4: "with D^{−1} the generalized inverse"
--   - encoding: J_p(I, A, B) for positive semidefinite A, B with ker B ⊆ ker A, extended by continuity with the conventions of Section 1.2 → Jp p 1 A B with B^{1−p}, log B, B^{−1} and A log A computed by cfc, where 0^q = 0 (q ≠ 0), log 0 = 0 and 0⁻¹ = 0; reason: these conventions put every function on the support of B and give 0 log 0 = 0, which is the continuous extension of Section 3.2
--   - encoding: M_d (and H_1, H_2, H_3) of dimension ≥ 1 → Matrix n n ℂ over a nonempty finite index type (`[Nonempty n]`); reason: n ≃ Fin d; the same matrices
--   - encoding: a finite family A_1, …, A_m (m ≥ 1) and sums over j → functions on a nonempty finite index type ι and Finset sums; reason: ι ≃ Fin m; the same families
--   - encoding: H_1 ⊗ H_2 (⊗ H_3), partial traces Tr_1, Tr_2, Tr_3, X ⊗ I → matrices indexed by m × n and m × (n × k), the published WildeQIT.partialTraceLeft / partialTraceRight, ptr3, ptrMid, Kronecker ⊗ₖ; reason: a fixed basis convention; the subscripts name the remaining systems exactly as in the paper
--   - encoding: traces of products such as Tr K*A^pKB^{1−p}, Tr KK*A log A (real numbers) → the real part of Matrix.trace; reason: on the stated domain these traces are real, so taking the real part changes no value
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Corollary 14, p. 16

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_e3.hex_1b.Def_JencovaRuskai_MatrixCalculus
import Definitions.hex_12.hex_66.Def_JencovaRuskai_Jp
import Definitions.hex_05.hex_2f.Def_JencovaRuskai_PartialTrace

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker

namespace JencovaRuskai

/-- arXiv:0903.2895v4, Corollary 14, p. 16 (PDF 41). Let `A_j` be positive semidefinite on
`ℂ^{d_1} ⊗ ℂ^{d_2}`, `A = Σ_j A_j`, and `p ∈ (0, 2)`. Then
`J_p(I_12, A, (Tr_2 A) ⊗ I_2) = Σ_j J_p(I_12, A_j, (Tr_2 A_j) ⊗ I_2)` (44) if and only if there are
`D_j ∈ M_{d_1}^+` with `ker D_j = ker Tr_2 A_j`, `[A_j, D_j ⊗ I] = 0` and
`A_j = A (D⁻¹ D_j ⊗ I)`, `D = Σ_j D_j` (`D⁻¹` the generalized inverse). -/
theorem corollary_14 {m n ι : Type} [Fintype m] [DecidableEq m] [Nonempty m] [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype ι] [Nonempty ι] (A : ι → Matrix (m × n) (m × n) ℂ) (hA : ∀ j, (A j).PosSemidef)
    (p : ℝ) (hp0 : 0 < p) (hp2 : p < 2) :
    Jp p 1 (∑ j, A j) (WildeQIT.partialTraceRight (∑ j, A j) ⊗ₖ (1 : Matrix n n ℂ)) =
        ∑ j, Jp p 1 (A j) (WildeQIT.partialTraceRight (A j) ⊗ₖ (1 : Matrix n n ℂ)) ↔
      ∃ D : ι → Matrix m m ℂ, (∀ j, (D j).PosSemidef) ∧
        (∀ j, LinearMap.ker (Matrix.toLin' (D j)) = LinearMap.ker (Matrix.toLin' (WildeQIT.partialTraceRight (A j)))) ∧
        (∀ j, A j * (D j ⊗ₖ (1 : Matrix n n ℂ)) = (D j ⊗ₖ (1 : Matrix n n ℂ)) * A j) ∧
        (∀ j, A j = (∑ i, A i) * ((ginv (∑ i, D i) * D j) ⊗ₖ (1 : Matrix n n ℂ))) := by sorry

end JencovaRuskai
