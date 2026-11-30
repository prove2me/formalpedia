-- Prove2me | Theorems.hex_d5.hex_14.Thm_GlobalTheory_GaussMean_ProdDensity_integral_Icc_eq
-- name    : GlobalTheory.GaussMean.ProdDensity.integral_Icc_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:47:18.071041+00:00
-- url     : https://prove2.me/theorems/d5141bba-19ea-5162-9688-d5cd69d56dd2
-- title:
--   Prod Density: integral Icc eq
-- statement:
--   The Prod Density construction uses the integral Icc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaussianPushforwardDensity.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaussianPushforwardDensity.lean#L29-L39

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
import Definitions.hex_cc.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianPushforwardDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.ProdDensity
open GlobalTheory.GaussMean.Density Filter Topology

theorem GlobalTheory.GaussMean.ProdDensity.integral_Icc_eq {n : ℕ} (ε : Fin n → Bool) {a c : ℝ} (ha : a ≠ 0) (hac : a ≤ c) :
    ∫ y in qEps ε ⁻¹' Set.Icc a c, gauss y = cdf ε c - cdf ε a := by sorry
