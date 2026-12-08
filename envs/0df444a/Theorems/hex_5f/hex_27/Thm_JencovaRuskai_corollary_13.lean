-- Prove2me | Theorems.hex_5f.hex_27.Thm_JencovaRuskai_corollary_13
-- name    : JencovaRuskai.corollary_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:15.989491+00:00
-- url     : https://prove2.me/theorems/5f27b382-86a3-5f82-a909-d714bbd1a3e7
-- title:
--   Corollary 13: equality in (34) iff the Hayden-Jozsa-Petz-Winter block structure of $A_{123}$ over $\mathcal H_2$
-- statement:
--   Let $A_{123}$ be positive semidefinite on $\mathcal H_1\otimes\mathcal H_2\otimes\mathcal H_3$ and $p\in(0,2)$. Equality holds in (34), $J_p(I_{23},A_{23},A_2\otimes I_3)=J_p(I_{123},A_{123},A_{12}\otimes I_3)$, if and only if
--   (i) $\mathcal H_2=\bigoplus_\nu\mathcal H^L_\nu\otimes\mathcal H^R_\nu$ and
--   (ii) $A_{123}=\bigoplus_\nu A^L_\nu\otimes A^R_\nu$ with $A^L_\nu$ positive semidefinite on $\mathcal H_1\otimes\mathcal H^L_\nu$ and $A^R_\nu$ positive semidefinite on $\mathcal H^R_\nu\otimes\mathcal H_3$.
--
--   Differences from the source:
--   - generalization: (34) stated for strictly positive A_123 → A_123 positive semidefinite, J_p the extension of Section 3.2; reason: the corollary is derived from Theorem 12, which is stated for positive semidefinite matrices (ker(A_12 ⊗ I_3) ⊆ ker A_123 and ker(A_2 ⊗ I_3) ⊆ ker A_23 hold automatically); positive definite A_123 is a special case
--   - reading: A^L_n ∈ B(H_1 ⊗ H^L_n), A^R_n ∈ B(H^R_n ⊗ H_3) (no "+") → A^L_ν, A^R_ν positive semidefinite; reason: a positive semidefinite tensor product of Hermitian factors can be rewritten with positive semidefinite factors, and (43) states F_L, F_R positive; the classes of A_123 coincide
--   - reading: H_2 = ⊕_n H^L_n ⊗ H^R_n → a finite family of dimensions l_ν, r_ν and a unitary W from ℂ^{d_2} onto ⊕_ν ℂ^{l_ν} ⊗ ℂ^{r_ν}; reason: a direct-sum decomposition of a Hilbert space is a unitary identification; summands of dimension 0 contribute nothing
--   - reading: equality in (34) with no range of p → the equivalence for each fixed p ∈ (0, 2); reason: derived from Theorem 12 (p ∈ (0, 2))
--   - encoding: J_p(I, A, B) for positive semidefinite A, B with ker B ⊆ ker A, extended by continuity with the conventions of Section 1.2 → Jp p 1 A B with B^{1−p}, log B, B^{−1} and A log A computed by cfc, where 0^q = 0 (q ≠ 0), log 0 = 0 and 0⁻¹ = 0; reason: these conventions put every function on the support of B and give 0 log 0 = 0, which is the continuous extension of Section 3.2
--   - encoding: M_d (and H_1, H_2, H_3) of dimension ≥ 1 → Matrix n n ℂ over a nonempty finite index type (`[Nonempty n]`); reason: n ≃ Fin d; the same matrices
--   - encoding: H_1 ⊗ H_2 (⊗ H_3), partial traces Tr_1, Tr_2, Tr_3, X ⊗ I → matrices indexed by m × n and m × (n × k), the published WildeQIT.partialTraceLeft / partialTraceRight, ptr3, ptrMid, Kronecker ⊗ₖ; reason: a fixed basis convention; the subscripts name the remaining systems exactly as in the paper
--   - encoding: traces of products such as Tr K*A^pKB^{1−p}, Tr KK*A log A (real numbers) → the real part of Matrix.trace; reason: on the stated domain these traces are real, so taking the real part changes no value
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Corollary 13, p. 15

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_12.hex_66.Def_JencovaRuskai_Jp
import Definitions.hex_05.hex_2f.Def_JencovaRuskai_PartialTrace
import Definitions.hex_a0.hex_24.Def_JencovaRuskai_BlockStructure

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker

namespace JencovaRuskai

/-- arXiv:0903.2895v4, Corollary 13, p. 15 (PDF 40): equality in (34). For `A_123` positive
semidefinite on `H_1 ⊗ H_2 ⊗ H_3` and `p ∈ (0, 2)`,
`J_p(I_23, A_23, A_2 ⊗ I_3) = J_p(I_123, A_123, A_12 ⊗ I_3)` if and only if
(i) `H_2 = ⊕_ν H^L_ν ⊗ H^R_ν` (up to a unitary identification) and
(ii) `A_123 = ⊕_ν A^L_ν ⊗ A^R_ν` with `A^L_ν ∈ B(H_1 ⊗ H^L_ν)⁺`, `A^R_ν ∈ B(H^R_ν ⊗ H_3)⁺`. -/
theorem corollary_13 {m n k : Type} [Fintype m] [DecidableEq m] [Nonempty m] [Fintype n] [DecidableEq n] [Nonempty n]
    [Fintype k] [DecidableEq k] [Nonempty k] (A : Matrix (m × (n × k)) (m × (n × k)) ℂ) (hA : A.PosSemidef)
    (p : ℝ) (hp0 : 0 < p) (hp2 : p < 2) :
    Jp p 1 (WildeQIT.partialTraceLeft A) (WildeQIT.partialTraceLeft (ptr3 A) ⊗ₖ (1 : Matrix k k ℂ)) = Jp p 1 A (tensorId3 (ptr3 A)) ↔
      IsMarkovBlock A := by sorry

end JencovaRuskai
