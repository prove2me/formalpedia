-- Prove2me | Theorems.hex_4d.hex_90.Thm_JencovaRuskai_theorem_11
-- name    : JencovaRuskai.theorem_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:57.354693+00:00
-- url     : https://prove2.me/theorems/4d902d1a-8817-5f54-a907-a709f287a1c7
-- title:
--   Theorem 11: for unitary $K$ equality for $J_p(K,\cdot,\cdot)$ reduces to $K=I$
-- statement:
--   Let $K$ be unitary, $A_j,B_j$ ($j=1,\dots,m$) positive definite, $A=\sum_jA_j$, $B=\sum_jB_j$, and $p\in(0,2]$. Then $J_p(K,A,B)=\sum_jJ_p(K,A_j,B_j)$ if and only if $J_p(I,A,KBK^*)=\sum_jJ_p(I,A_j,KB_jK^*)$.
--
--   Differences from the source:
--   - reading: the statement fixes no p → the equivalence for each p ∈ (0, 2]; reason: the proof J_p(K, A, B) = J_p(I, A, KBK*) works for each p in the domain (0, 2] of (7)
--   - reading: A_j, B_j unqualified → positive definite; reason: Theorem 11 continues the general-K setting of Section 3.1, where J_p(K, ·, ·) is defined only for strictly positive matrices
--   - encoding: M_d (and H_1, H_2, H_3) of dimension ≥ 1 → Matrix n n ℂ over a nonempty finite index type (`[Nonempty n]`); reason: n ≃ Fin d; the same matrices
--   - encoding: a finite family A_1, …, A_m (m ≥ 1) and sums over j → functions on a nonempty finite index type ι and Finset sums; reason: ι ≃ Fin m; the same families
--   - encoding: J_p(K, A, B) defined by Eq. (6) → Jp p K A B, the explicit form Eq. (7); reason: Eq. (7) is the paper's own evaluation of (6) on positive definite pairs, for p ∈ (0, 2]
--   - encoding: traces of products such as Tr K*A^pKB^{1−p}, Tr KK*A log A (real numbers) → the real part of Matrix.trace; reason: on the stated domain these traces are real, so taking the real part changes no value
--   - encoding: A^p, log A, B^{−1}, A^{it} of positive definite matrices by the spectral theorem → mpow, mlog, ginv, ipow: the continuous functional calculus cfc of Hermitian matrices; reason: on positive definite matrices cfc is the spectral-theorem matrix function used by the paper
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Theorem 11, p. 14

import Mathlib
import Definitions.hex_12.hex_66.Def_JencovaRuskai_Jp

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker

namespace JencovaRuskai

/-- arXiv:0903.2895v4, Theorem 11, p. 14 (PDF 39): unitary `K` reduces to `K = I`. If `K` is
unitary, `A_j, B_j` are positive definite, `A = Σ_j A_j`, `B = Σ_j B_j` and `p ∈ (0, 2]`, then
`J_p(K, A, B) = Σ_j J_p(K, A_j, B_j)` if and only if
`J_p(I, A, KBK*) = Σ_j J_p(I, A_j, K B_j K*)`. -/
theorem theorem_11 {n ι : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι] [Nonempty ι]
    (K : Matrix n n ℂ) (hK : K ∈ Matrix.unitaryGroup n ℂ) (A B : ι → Matrix n n ℂ)
    (hA : ∀ j, (A j).PosDef) (hB : ∀ j, (B j).PosDef) (p : ℝ) (hp0 : 0 < p) (hp2 : p ≤ 2) :
    Jp p K (∑ j, A j) (∑ j, B j) = ∑ j, Jp p K (A j) (B j) ↔
      Jp p 1 (∑ j, A j) (K * (∑ j, B j) * Kᴴ) = ∑ j, Jp p 1 (A j) (K * B j * Kᴴ) := by sorry

end JencovaRuskai
