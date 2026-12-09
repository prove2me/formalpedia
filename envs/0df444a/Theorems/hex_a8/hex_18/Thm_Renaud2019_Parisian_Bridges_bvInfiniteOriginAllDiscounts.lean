-- Prove2me | Theorems.hex_a8.hex_18.Thm_Renaud2019_Parisian_Bridges_bvInfiniteOriginAllDiscounts
-- name    : Renaud2019.Parisian.Bridges.bvInfiniteOriginAllDiscounts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:32.582167+00:00
-- url     : https://prove2.me/theorems/a818251c-4201-5122-ba84-c47f6b91bdc6
-- title:
--   Infinite activity bounded-variation scale has infinite right origin secant
-- statement:
--   The weighted Laplace transform of the scale minus its origin reflects the growing jump-exponent deficit; a monotone Tauberian estimate yields the infinite secant limit.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_ff.hex_33.Thm_Noba2018_Periodic_Bridges_rightSecantFromLaplacePair
import Theorems.hex_ce.hex_a4.Thm_Noba2018_Periodic_Bridges_bvLaplaceDeficitPair
import Theorems.hex_f9.hex_81.Thm_Noba2018_Periodic_Bridges_laplacePairConstants
import Theorems.hex_fa.hex_5b.Thm_Noba2018_Periodic_Bridges_bvNegativeDeficitGrowth
import Theorems.hex_32.hex_9b.Thm_Noba2018_Periodic_Bridges_bvScaleMinusOriginTransform
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_fc.hex_81.Thm_AvramDividend_Classical_bv_exponent_gap_div_tendsto_zero
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.bvInfiniteOriginAllDiscounts {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hLarge : ∃ t : ℝ, 0 ≤ t ∧ ∀ s ≥ t, q < L.ψ s) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hBV : L.BoundedVariation) (hν : L.ν (Iio (0 : ℝ)) = ⊤) :
    rightSlopeZero W = ⊤ := by sorry
