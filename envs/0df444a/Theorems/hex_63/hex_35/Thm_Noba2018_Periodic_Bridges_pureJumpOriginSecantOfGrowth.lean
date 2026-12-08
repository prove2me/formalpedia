-- Prove2me | Theorems.hex_63.hex_35.Thm_Noba2018_Periodic_Bridges_pureJumpOriginSecantOfGrowth
-- name    : Noba2018.Periodic.Bridges.pureJumpOriginSecantOfGrowth
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:37:53.537172+00:00
-- url     : https://prove2.me/theorems/6335a9fd-1e1f-55ba-948a-da6891843cd0
-- title:
--   Infinite scale secant via subquadratic pure-jump Laplace growth
-- statement:
--   Use the doubled-rate reciprocal comparison and the actual positive scale transform.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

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

theorem Noba2018.Periodic.Bridges.pureJumpOriginSecantOfGrowth {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hW0 : W 0 = 0)
    (hDbl : ∀ᶠ θ : ℝ in atTop, L.ψ (2*θ)-q ≤ 8*(L.ψ θ-q))
    (hSubQ : Tendsto (fun θ : ℝ => (L.ψ θ-q)/θ^2) atTop (𝓝 0)) :
    rightSlopeZero W = ⊤ := by sorry
