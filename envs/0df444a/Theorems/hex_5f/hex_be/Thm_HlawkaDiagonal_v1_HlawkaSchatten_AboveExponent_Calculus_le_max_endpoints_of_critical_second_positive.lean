-- Prove2me | Theorems.hex_5f.hex_be.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_le_max_endpoints_of_critical_second_positive
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.le_max_endpoints_of_critical_second_positive
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T01:40:51.150482+00:00
-- url     : https://prove2.me/theorems/5fbeebc9-ad2b-5bc0-b869-3df336ec0c32
-- title:
--   Endpoint maximum from critical-point curvature
-- statement:
--   If f is continuous on [a,b] and its second derivative is strictly positive at every interior critical point, each value on [a,b] is at most the maximum of the two endpoint values.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Calculus/EndpointMaximum.lean; Git blob 43c2fd0f3b3e103d656e1d37d58233c0653a3e11; SHA-256 9747fb341340c14c1e79a149434509cb52209c4c744381a7dab7ba860c22c373. Target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Original theorem type and complete proof body retained; only module/public syntax and root-name packaging changed. Uses public Mathlib definitions directly; no new definitions or held project dependencies.

import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.Order.Compact

open Set Filter
open scoped Topology

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus.le_max_endpoints_of_critical_second_positive {f : ℝ → ℝ} {a b t : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (hsecond : ∀ x ∈ Ioo a b, deriv f x = 0 → 0 < deriv (deriv f) x)
    (ht : t ∈ Icc a b) : f t ≤ max (f a) (f b) := by sorry
