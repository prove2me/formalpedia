-- Prove2me | Theorems.hex_7f.hex_c7.Thm_Prove2MeUpperLowerLurothInterval_Ioc_subset_setSum_of_isolated_endpoints
-- name    : Prove2MeUpperLowerLurothInterval.Ioc_subset_setSum_of_isolated_endpoints
-- status  : Proved
-- author  : @もち
-- created : 2026-12-09T10:56:17.270392+00:00
-- url     : https://prove2.me/theorems/7fc73662-316c-5588-92ec-9e2712e5080f
-- title:
--   Endpoint-avoidance from left-isolation of non-B points in S
-- statement:
--   For $k \ge 3$, if every point of $\overline{L_{\ge k}} \setminus L_{\ge k}$ is isolated from the left in $\overline{L_{\ge k}}$, then the $J_x$ compactness and cylinder-gap argument eliminates all endpoints in $\overline{L_{\ge k}} \setminus L_{\ge k}$ on $(a, 1+a]$.
-- source:
--   Gravgaard–Lee, Conjecture 2.6 (Section 3, Facts 2-3 & conclusion)

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Definitions.hex_c3.hex_43.Def_Prove2MeUpperLowerLurothInterval_Prefix
open Prove2MeUpperLowerLurothInterval

theorem Prove2MeUpperLowerLurothInterval.Ioc_subset_setSum_of_isolated_endpoints (k : ℕ) (hk : 3 ≤ k) (hA : IsCompact (upperDigitSet k)) (hS : IsCompact (closure (lowerDigitSet k))) (hclos : setSum (upperDigitSet k) (closure (lowerDigitSet k)) = Set.Icc (diameter k) (1 + diameter k)) (hiso : ∀ e ∈ closure (lowerDigitSet k), e ∉ lowerDigitSet k → ∃ δ > 0, ∀ y ∈ closure (lowerDigitSet k), e - δ < y → e ≤ y) : Set.Ioc (diameter k) (1 + diameter k) ⊆ setSum (upperDigitSet k) (lowerDigitSet k) := by sorry
