-- Prove2me | Theorems.hex_a8.hex_bf.Thm_ChoresWMMS_a2_pipeline
-- name    : ChoresWMMS.a2_pipeline
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:59:01.810207+00:00
-- url     : https://prove2.me/theorems/a8bfe61d-1df8-56fc-8ea5-ad4b343cfd4b
-- title:
--   Approximate shares + LP + rounding give a $(2\alpha+\epsilon)$-WMMS allocation
-- statement:
--   This is the mathematical core of Theorem 2 (Appendix A.2): approximate maximin shares, the (corrected) assignment LP, and its rounding.
--
--   Let $I$ be an instance with positive weights and nonnegative costs, let $\alpha\ge1$ and $\epsilon>0$. Suppose the numbers $\mu_i$ approximate the weighted maximin shares:
--
--   $$
--   \mathrm{WMMS}_i\le\mu_i\le\Big(1+\frac{\epsilon}{2\alpha}\Big)\mathrm{WMMS}_i\qquad\text{for every agent } i .
--   $$
--
--   Suppose also that some allocation is $\alpha$-WMMS. Consider the linear program in $x=(x_{ij})$:
--   - $x_{ij}\ge0$ and $\sum_i x_{ij}=1$ for every item $e_j$;
--   - $x_{ij}>0$ only if $v_i(e_j)\le\alpha\mu_i$;
--   - $\sum_j v_i(e_j)x_{ij}\le\alpha\mu_i$ for every agent $i$.
--
--   Then:
--   1. the program is feasible;
--   2. every feasible solution can be rounded to an integral allocation that is $(2\alpha+\epsilon)$-WMMS.
--
--   Together with the approximation scheme for $\mathrm{WMMS}_i$ (`ChoresWMMS.wmms_ptas`) and a polynomial-time LP solver, this is the algorithm of Theorem 2. The eligibility threshold is $\alpha\mu_i$ rather than $\mu_i$ as printed, because with the printed threshold the program can be infeasible (`ChoresWMMS.a2_lp_infeasible`).
-- source:
--   arXiv:2510.06581v2, Appendix A.2 (Proof of Theorem 2), pp. 29-30: the perturbed LP with thresholds alpha(1+eps/2alpha)WMMS_i and its rounding [29]; eligibility corrected to alpha*mu_i

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

theorem a2_pipeline {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : I.Valid)
    (α ε : ℝ) (hα : 1 ≤ α) (hε : 0 < ε) (μ : Fin n → ℝ)
    (hμ : ∀ i, WMMS I i ≤ μ i ∧ μ i ≤ (1 + ε / (2 * α)) * WMMS I i)
    (hex : ∃ A : Fin m → Fin n, IsApproxWMMS I α A) :
    (∃ x : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ x i j) ∧ (∀ j, ∑ i, x i j = 1) ∧
      (∀ i j, 0 < x i j → I.v i j ≤ α * μ i) ∧ (∀ i, ∑ j, I.v i j * x i j ≤ α * μ i)) ∧
    ∀ x : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ x i j) → (∀ j, ∑ i, x i j = 1) →
      (∀ i j, 0 < x i j → I.v i j ≤ α * μ i) → (∀ i, ∑ j, I.v i j * x i j ≤ α * μ i) →
      ∃ A : Fin m → Fin n, IsApproxWMMS I (2 * α + ε) A := by sorry

end ChoresWMMS
