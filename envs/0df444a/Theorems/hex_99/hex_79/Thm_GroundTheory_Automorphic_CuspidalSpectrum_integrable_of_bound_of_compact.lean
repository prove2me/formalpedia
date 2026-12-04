-- Prove2me | Theorems.hex_99.hex_79.Thm_GroundTheory_Automorphic_CuspidalSpectrum_integrable_of_bound_of_compact
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.integrable_of_bound_of_compact
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:50:13.211898+00:00
-- url     : https://prove2.me/theorems/9979d94b-91a3-51a0-93f4-4a6314f8734d
-- title:
--   Cuspidal Spectrum: integrable of bound of compact
-- statement:
--   The Cuspidal Spectrum construction uses the integrable of bound of compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L166-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsMeasure.lean#L166-L173

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_b4.hex_b2.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.integrable_of_bound_of_compact {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {m : Measure X} [IsFiniteMeasureOnCompacts m] {f : X → ℂ}
    (hf : AEStronglyMeasurable f m) {C : Set X} (hC : IsCompact C) (M : ℝ) (hM : ∀ x ∈ C, ‖f x‖ ≤ M)
    (h0 : ∀ x ∉ C, f x = 0) : Integrable f m := by sorry
