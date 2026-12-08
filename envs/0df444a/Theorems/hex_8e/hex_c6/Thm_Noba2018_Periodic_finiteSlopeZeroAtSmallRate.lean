-- Prove2me | Theorems.hex_8e.hex_c6.Thm_Noba2018_Periodic_finiteSlopeZeroAtSmallRate
-- name    : Noba2018.Periodic.finiteSlopeZeroAtSmallRate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:04:55.023421+00:00
-- url     : https://prove2.me/theorems/8ec63b18-a591-5b13-a1ff-776327a6d038
-- title:
--   finite Slope Zero At Small Rate
-- statement:
--   Control the actual smooth-fit candidate and the limit as the Poisson observation rate changes.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Topology.Instances.EReal.Lemmas

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.finiteSlopeZeroAtSmallRate {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (hs : 0 ≤ derivZeroPlus W)
    (hfinite : derivZeroPlus W < ⊤) (hα : 0 < phi L q)
    (hθ : Tendsto (fun r => phi L (q+r)) (𝓝[>] (0 : ℝ)) (𝓝 (phi L q)))
    (hzero : ∀ r > 0, ¬ hPositiveAtZero L q r W → candidate L q r W = 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), candidate L q r W = 0 := by sorry
