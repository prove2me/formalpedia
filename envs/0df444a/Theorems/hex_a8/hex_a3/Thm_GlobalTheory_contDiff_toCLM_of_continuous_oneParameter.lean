-- Prove2me | Theorems.hex_a8.hex_a3.Thm_GlobalTheory_contDiff_toCLM_of_continuous_oneParameter
-- name    : GlobalTheory.contDiff_toCLM_of_continuous_oneParameter
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:19.771437+00:00
-- url     : https://prove2.me/theorems/a8a3c747-08a1-5e0f-9bf5-428ef8a08875
-- title:
--   Global Theory: cont Diff to CLM of continuous one Parameter
-- statement:
--   The Global Theory construction uses the cont Diff to CLM of continuous one Parameter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContDiffContinuousOneParameterFiniteDimensionalL.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContDiffContinuousOneParameterFiniteDimensionalL.lean#L8-L16

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffOfContinuousOneParameter
import Definitions.hex_14.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContDiffContinuousOneParameterFiniteDimensionalL
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.contDiff_toCLM_of_continuous_oneParameter {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (A : ℝ → W →ₗ[ℝ] W)
    (hc : ∀ w, Continuous fun t => A t w) (hadd : ∀ s t, A (s + t) = (A s).comp (A t)) (h0 : A 0 = LinearMap.id) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => LinearMap.toContinuousLinearMap (A t)) := by sorry
