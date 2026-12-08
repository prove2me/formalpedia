-- Prove2me | Theorems.hex_96.hex_eb.Thm_Noba2018_Periodic_Bridges_boundedActualOrigin
-- name    : Noba2018.Periodic.Bridges.boundedActualOrigin
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:36:22.557721+00:00
-- url     : https://prove2.me/theorems/96eb4e9d-de77-5838-ad4c-f7540832d8fc
-- title:
--   Actual bounded-variation scale at the origin
-- statement:
--   Use the proved asymptotic slope identity for the exact Laplace exponent and its positive bounded-variation drift.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_76.hex_a6.Thm_Kyprianou_Ch09_B1_sourceScaleOriginFromAsymptoticSlopeV1
import Theorems.hex_fc.hex_81.Thm_AvramDividend_Classical_bv_exponent_gap_div_tendsto_zero
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.boundedActualOrigin {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hBV : L.BoundedVariation) : W 0 = 1/L.drift := by sorry
