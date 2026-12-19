-- Prove2me | Theorems.hex_75.hex_32.Thm_ChoresWMMS_ELB_family_factors_below_e
-- name    : ChoresWMMS.ELB.family_factors_below_e
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:29:03.338876+00:00
-- url     : https://prove2.me/theorems/7532f517-5d52-5727-bd3b-8bc39b153440
-- title:
--   $\gamma(I_{t,K})<e$ for all $t,K$, and $\sup_{t,K}\gamma(I_{t,K})=e$
-- statement:
--   The lower-bound family $I_{t,K}$ never forces a factor of $e$ or more, yet its factors come arbitrarily close to $e$.
--
--   For integers $t\ge 4$ and $K\ge t+1$ let $I_{t,K}$ be the explicit instance of Theorem 5.2 of Nguyen, Elbassioni and Rothe, and let
--   $$
--   \gamma(I_{t,K})=\inf\{\beta:\ I_{t,K}\text{ admits a }\beta\text{-WMMS allocation}\}
--   $$
--   be its optimal existence factor. Then:
--
--   1. For every $t\ge4$ and $K\ge t+1$,
--   $$
--   \gamma(I_{t,K})\;<\;e .
--   $$
--   2. For every $\varepsilon>0$ there are $t\ge4$ and $K\ge t+1$ with
--   $$
--   \gamma(I_{t,K})\;>\;e-\varepsilon .
--   $$
--
--   Hence $\sup_{t,K}\gamma(I_{t,K})=e$ and the supremum is not attained. This is the remark in the Conclusion (Section 6) of the paper that "the constructed family itself admits allocations whose factors converge to $e$, so this construction cannot yield a stronger bound": the upper estimate $\gamma(I_{t,K})\le(1+1/t)^{t-1}$ of Equation (22) lies strictly below $e$, while the lower estimate approaches $e$ along $K=t^2$.
--
--   **Formalization Note** $I_{t,K}$ is `ChoresWMMS.ELB.inst t K` on agents and chores `Node K`; $\gamma$ is written as the `sInf` of the set of $\beta$ for which an allocation satisfying `IsApproxWMMS` exists.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 6 (Conclusion), p. 14-15: 'As shown in Section 5, the constructed family itself admits allocations whose factors converge to e, so this construction cannot yield a stronger bound'; Theorem 5.2, Equation (22): (1+1/t)^{t-3} K/(K+t-1) <= gamma(I_{t,K}) <= (1+1/t)^{t-1}

import Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound
import Mathlib.Analysis.SpecialFunctions.Exp

namespace ChoresWMMS.ELB

theorem family_factors_below_e :
    (∀ (t : ℕ), 4 ≤ t → ∀ (K : ℕ) [NeZero K], t + 1 ≤ K →
      sInf {β : ℝ | ∃ A : Node K → Node K, IsApproxWMMS (inst t K) β A} < Real.exp 1) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (t K : ℕ) (_ : NeZero K), 4 ≤ t ∧ t + 1 ≤ K ∧
      Real.exp 1 - ε < sInf {β : ℝ | ∃ A : Node K → Node K, IsApproxWMMS (inst t K) β A}) := by sorry

end ChoresWMMS.ELB
