-- Prove2me | Theorems.hex_71.hex_5b.Thm_ChoresWMMS_gamma_eq_min_max
-- name    : ChoresWMMS.gamma_eq_min_max
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:40:25.175624+00:00
-- url     : https://prove2.me/theorems/715bcfb3-e891-5cf1-adcd-e27e303c8323
-- title:
--   $\gamma(I)=\min_A\max_i v_i(A_i)/\mu_i$ equals the least feasible WMMS factor
-- statement:
--   The optimal WMMS factor of an instance is a min–max ratio, and it is attained.
--
--   Let $I$ be a finite chore instance whose agents all have positive weighted maximin share $\mu_i=\mathrm{WMMS}_i>0$. Section 5 defines its optimal WMMS factor as
--   $$
--   \gamma(I)=\min_{(A_1,\dots,A_n)}\ \max_{i\in N}\ \frac{v_i(A_i)}{\mu_i},
--   $$
--   the minimum over all complete allocations. Then $\gamma(I)$ coincides with the smallest feasible approximation factor,
--   $$
--   \gamma(I)=\inf\{\beta:\ I\text{ admits a }\beta\text{-WMMS allocation}\},
--   $$
--   and the infimum is attained: some allocation is $\gamma(I)$-WMMS.
--
--   This connects the paper's definition of $\gamma$ with the formulation used in the lower-bound statements (Theorem 5.2 and its consequences), where $\gamma(I_{t,K})$ is written as an infimum of feasible factors.
--
--   **Formalization Note** Allocations are maps $A:M\to N$ with bundles `bundle A i`; the minimum and maximum are `Finset.inf'`/`Finset.sup'` over all allocations and agents, and the infimum is `sInf`.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 5, p. 10-11: 'For a problem instance I with positive weighted maximin shares, define γ(I) = min_{(A_1,...,A_n)} max_{i∈N} v_i(A_i)/µ_i, Γ = sup_I γ(I).'

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem gamma_eq_min_max {N M : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
    (I : Instance N M) (hμ : ∀ i, 0 < WMMS I i) :
    sInf {β : ℝ | ∃ A : M → N, IsApproxWMMS I β A} =
      (univ : Finset (M → N)).inf' univ_nonempty
        (fun A => univ.sup' univ_nonempty (fun i => I.cost i (bundle A i) / WMMS I i)) ∧
    ∃ A : M → N, IsApproxWMMS I (sInf {β : ℝ | ∃ A : M → N, IsApproxWMMS I β A}) A := by sorry

end ChoresWMMS
