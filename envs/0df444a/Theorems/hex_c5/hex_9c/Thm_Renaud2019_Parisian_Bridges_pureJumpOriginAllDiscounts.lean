-- Prove2me | Theorems.hex_c5.hex_9c.Thm_Renaud2019_Parisian_Bridges_pureJumpOriginAllDiscounts
-- name    : Renaud2019.Parisian.Bridges.pureJumpOriginAllDiscounts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:46.921231+00:00
-- url     : https://prove2.me/theorems/c59c1b9e-1c5a-5e2a-bfa8-2cfd6fd61205
-- title:
--   Pure-jump unbounded-variation scale has infinite right origin secant
-- statement:
--   A doubled-exponent bound and the subquadratic exponent growth turn the exact scale transform into a growing lower bound for the right origin secant.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_ff.hex_33.Thm_Noba2018_Periodic_Bridges_rightSecantFromLaplacePair
import Theorems.hex_ea.hex_02.Thm_Noba2018_Periodic_Bridges_laplaceReciprocalPair
import Theorems.hex_99.hex_f4.Thm_Noba2018_Periodic_Bridges_laplaceReciprocalGrowth
import Theorems.hex_f9.hex_81.Thm_Noba2018_Periodic_Bridges_laplacePairConstants
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.pureJumpOriginAllDiscounts {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hLarge : ∃ t : ℝ, 0 ≤ t ∧ ∀ s ≥ t, q < L.ψ s) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hW0 : W 0 = 0)
    (hDbl : ∀ᶠ θ : ℝ in atTop, L.ψ (2*θ)-q ≤ 8*(L.ψ θ-q))
    (hSubQ : Tendsto (fun θ : ℝ => (L.ψ θ-q)/θ^2) atTop (𝓝 0)) :
    rightSlopeZero W = ⊤ := by sorry
