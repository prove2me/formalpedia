-- Prove2me | Theorems.hex_63.hex_e7.Thm_JencovaRuskai_theorem_7
-- name    : JencovaRuskai.theorem_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:45.831237+00:00
-- url     : https://prove2.me/theorems/63e729c1-4402-583c-8bd5-00ab33be1def
-- title:
--   Theorem 7: monotonicity of $J_p$ under the partial trace $\operatorname{Tr}_1$ for $K_{12}=V_1\otimes K_2$
-- statement:
--   Let $A_{12},B_{12}$ be positive definite on $\mathbb C^{d_1}\otimes\mathbb C^{d_2}$, $V_1\in M_{d_1}$ unitary, $K_2\in M_{d_2}$ arbitrary, $K_{12}=V_1\otimes K_2$, and $p\in(0,2]$. Then
--   $$J_p(K_2,A_2,B_2)\le J_p(K_{12},A_{12},B_{12}),\qquad A_2=\operatorname{Tr}_1A_{12},\ B_2=\operatorname{Tr}_1B_{12}.\qquad(28)$$
--
--   Differences from the source:
--   - reading: "J_p as in (7)" with no range of p → every p ∈ (0, 2]; reason: Eq. (7) defines J_p for p ∈ (0, 2]; the proof uses only Theorem 2, which holds there
--   - encoding: M_d (and H_1, H_2, H_3) of dimension ≥ 1 → Matrix n n ℂ over a nonempty finite index type (`[Nonempty n]`); reason: n ≃ Fin d; the same matrices
--   - encoding: H_1 ⊗ H_2 (⊗ H_3), partial traces Tr_1, Tr_2, Tr_3, X ⊗ I → matrices indexed by m × n and m × (n × k), the published WildeQIT.partialTraceLeft / partialTraceRight, ptr3, ptrMid, Kronecker ⊗ₖ; reason: a fixed basis convention; the subscripts name the remaining systems exactly as in the paper
--   - encoding: J_p(K, A, B) defined by Eq. (6) → Jp p K A B, the explicit form Eq. (7); reason: Eq. (7) is the paper's own evaluation of (6) on positive definite pairs, for p ∈ (0, 2]
--   - encoding: traces of products such as Tr K*A^pKB^{1−p}, Tr KK*A log A (real numbers) → the real part of Matrix.trace; reason: on the stated domain these traces are real, so taking the real part changes no value
--   - encoding: A^p, log A, B^{−1}, A^{it} of positive definite matrices by the spectral theorem → mpow, mlog, ginv, ipow: the continuous functional calculus cfc of Hermitian matrices; reason: on positive definite matrices cfc is the spectral-theorem matrix function used by the paper
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Theorem 7, p. 10

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_12.hex_66.Def_JencovaRuskai_Jp
import Definitions.hex_05.hex_2f.Def_JencovaRuskai_PartialTrace

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker

namespace JencovaRuskai

/-- arXiv:0903.2895v4, Theorem 7, Eq. (28), p. 10 (PDF 35): monotonicity under the partial trace.
Let `A_12, B_12` be positive definite on `ℂ^{d_1} ⊗ ℂ^{d_2}`, `K_12 = V_1 ⊗ K_2` with `V_1` unitary
in `M_{d_1}` and `K_2 ∈ M_{d_2}` arbitrary, and `p ∈ (0, 2]`. Then
`J_p(K_2, A_2, B_2) ≤ J_p(K_12, A_12, B_12)` with `A_2 = Tr_1 A_12`, `B_2 = Tr_1 B_12`. -/
theorem theorem_7 {m n : Type} [Fintype m] [DecidableEq m] [Nonempty m] [Fintype n] [DecidableEq n] [Nonempty n]
    (V : Matrix m m ℂ) (hV : V ∈ Matrix.unitaryGroup m ℂ) (K : Matrix n n ℂ)
    (A B : Matrix (m × n) (m × n) ℂ) (hA : A.PosDef) (hB : B.PosDef)
    (p : ℝ) (hp0 : 0 < p) (hp2 : p ≤ 2) :
    Jp p K (WildeQIT.partialTraceLeft A) (WildeQIT.partialTraceLeft B) ≤ Jp p (V ⊗ₖ K) A B := by sorry

end JencovaRuskai
