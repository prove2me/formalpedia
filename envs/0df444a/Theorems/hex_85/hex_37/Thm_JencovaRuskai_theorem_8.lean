-- Prove2me | Theorems.hex_85.hex_37.Thm_JencovaRuskai_theorem_8
-- name    : JencovaRuskai.theorem_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:00.098898+00:00
-- url     : https://prove2.me/theorems/8537fc5d-0ca8-59b6-b225-0ff04d384dcc
-- title:
--   Theorem 8: equality in the joint convexity of $J_p(K,\cdot,\cdot)$ is independent of $p\in(0,2)$ — five equivalent conditions
-- statement:
--   Fix any $K\in M_d$ and positive definite $A_1,\dots,A_m$, $B_1,\dots,B_m$ ($m\ge1$); put $A=\sum_jA_j$, $B=\sum_jB_j$. The following are equivalent:
--   (a) $J_p(K,A,B)=\sum_jJ_p(K,A_j,B_j)$ for all $p\in(0,2)$;
--   (b) $J_p(K,A,B)=\sum_jJ_p(K,A_j,B_j)$ for some $p\in(0,2)$;
--   (c) $(\Delta_{A_jB_j}+tI)^{-1}(K)=(\Delta_{AB}+tI)^{-1}(K)$ for all $j$ and all $t>0$;
--   (d) $A_j^{it}KB_j^{-it}=A^{it}KB^{-it}$ for all $j$ and all $t>0$;
--   (e) $(\log A-\log A_j)K=K(\log B-\log B_j)$ for all $j$.
--   Here $\Delta_{XY}=L_XR_Y^{-1}$ is the linear map $Z\mapsto XZY^{-1}$ of $M_d$ and $X^{it}=\exp(it\log X)$.
--
--   Differences from the source:
--   - reading: "for fixed K" → every K ∈ M_d(ℂ) (not assumed invertible, Hermitian or unitary); reason: Section 3.1 treats arbitrary K
--   - reading: A_j, B_j unqualified → positive definite; reason: Theorem 8 is stated in Section 3.1, which continues Theorem 2 on strictly positive matrices; Section 3.2 passes to semidefinite matrices for K = I only
--   - encoding: (∆_{XY} + tI)^{−1}(K) → Ring.inverse of relModular X Y + t·1 in the ring of linear maps of M_d, applied to K; reason: ∆_{XY} has positive spectrum for X, Y positive definite, so ∆ + tI is invertible for t > 0 and no default value occurs
--   - encoding: M_d (and H_1, H_2, H_3) of dimension ≥ 1 → Matrix n n ℂ over a nonempty finite index type (`[Nonempty n]`); reason: n ≃ Fin d; the same matrices
--   - encoding: a finite family A_1, …, A_m (m ≥ 1) and sums over j → functions on a nonempty finite index type ι and Finset sums; reason: ι ≃ Fin m; the same families
--   - encoding: J_p(K, A, B) defined by Eq. (6) → Jp p K A B, the explicit form Eq. (7); reason: Eq. (7) is the paper's own evaluation of (6) on positive definite pairs, for p ∈ (0, 2]
--   - encoding: traces of products such as Tr K*A^pKB^{1−p}, Tr KK*A log A (real numbers) → the real part of Matrix.trace; reason: on the stated domain these traces are real, so taking the real part changes no value
--   - encoding: A^p, log A, B^{−1}, A^{it} of positive definite matrices by the spectral theorem → mpow, mlog, ginv, ipow: the continuous functional calculus cfc of Hermitian matrices; reason: on positive definite matrices cfc is the spectral-theorem matrix function used by the paper
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Theorem 8, p. 12

import Mathlib
import Definitions.hex_e3.hex_1b.Def_JencovaRuskai_MatrixCalculus
import Definitions.hex_12.hex_66.Def_JencovaRuskai_Jp

set_option autoImplicit false

open Matrix
open scoped ComplexOrder Kronecker

namespace JencovaRuskai

/-- arXiv:0903.2895v4, Theorem 8, p. 12 (PDF 37): equality in the joint convexity of
`J_p(K, ·, ·)`, independent of `p`. Fix any `K ∈ M_d` and a finite nonempty family of positive
definite `A_j, B_j`; put `A = Σ_j A_j`, `B = Σ_j B_j`. The following are equivalent:
(a) `J_p(K, A, B) = Σ_j J_p(K, A_j, B_j)` for all `p ∈ (0, 2)`;
(b) `J_p(K, A, B) = Σ_j J_p(K, A_j, B_j)` for some `p ∈ (0, 2)`;
(c) `(∆_{A_jB_j} + tI)⁻¹(K) = (∆_{AB} + tI)⁻¹(K)` for all `j` and all `t > 0`;
(d) `A_j^{it} K B_j^{−it} = A^{it} K B^{−it}` for all `j` and all `t > 0`;
(e) `(log A − log A_j) K = K (log B − log B_j)` for all `j`.
Here `∆_{XY} = L_X R_Y⁻¹ : Z ↦ X Z Y⁻¹` on `M_d` and `X^{is} = exp(is log X)`. -/
theorem theorem_8 {n ι : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype ι] [Nonempty ι]
    (K : Matrix n n ℂ) (A B : ι → Matrix n n ℂ) (hA : ∀ j, (A j).PosDef)
    (hB : ∀ j, (B j).PosDef) :
    List.TFAE
      [∀ p ∈ Set.Ioo (0 : ℝ) 2, Jp p K (∑ j, A j) (∑ j, B j) = ∑ j, Jp p K (A j) (B j),
       ∃ p ∈ Set.Ioo (0 : ℝ) 2, Jp p K (∑ j, A j) (∑ j, B j) = ∑ j, Jp p K (A j) (B j),
       ∀ j, ∀ t : ℝ, 0 < t → resolvent (A j) (B j) t K = resolvent (∑ i, A i) (∑ i, B i) t K,
       ∀ j, ∀ t : ℝ, 0 < t →
         ipow (A j) t * K * ipow (B j) (-t) = ipow (∑ i, A i) t * K * ipow (∑ i, B i) (-t),
       ∀ j, (mlog (∑ i, A i) - mlog (A j)) * K = K * (mlog (∑ i, B i) - mlog (B j))] := by sorry

end JencovaRuskai
