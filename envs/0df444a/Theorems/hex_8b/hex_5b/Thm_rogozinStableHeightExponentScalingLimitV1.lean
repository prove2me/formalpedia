-- Prove2me | Theorems.hex_8b.hex_5b.Thm_rogozinStableHeightExponentScalingLimitV1
-- name    : rogozinStableHeightExponentScalingLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:47:56.185064+00:00
-- url     : https://prove2.me/theorems/8b5b9cee-8cf4-53ca-ab27-18c56aedfbab
-- title:
--   Stable height exponent from a time-power Wiener–Hopf ratio
-- statement:
--   A positive-discount ladder ratio with time exponent c q^rho and the stable scaled supremum transform depends homogeneously on the height parameter and discount; right continuity at zero discount forces its height exponent to equal its value at one times the power of index alpha rho.
-- source:
--   Kyprianou Chapter 7, Exercises 7.4 and 7.7; Chapter 6, Theorem 6.16

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Filter Set
open scoped Topology
set_option autoImplicit false

theorem rogozinStableHeightExponentScalingLimitV1 (κ : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (alpha rho c : ℝ)
    (ha : 0 < alpha) (hc : 0 < c)
    (hL : ∀ s : ℝ, 0 < s → 0 < L s)
    (hRatio : ∀ q l : ℝ, 0 < q → 0 < l →
      κ q l * L (l * q ^ (-(1/alpha))) = c * q ^ rho)
    (hBoundary : ∀ l : ℝ, 0 < l →
      Tendsto (fun q => κ q l) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (κ 0 l))) :
    ∀ l : ℝ, 0 < l → κ 0 l = l ^ (alpha*rho) * κ 0 1 := by sorry
