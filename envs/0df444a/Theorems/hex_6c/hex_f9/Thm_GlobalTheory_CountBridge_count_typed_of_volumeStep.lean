-- Prove2me | Theorems.hex_6c.hex_f9.Thm_GlobalTheory_CountBridge_count_typed_of_volumeStep
-- name    : GlobalTheory.CountBridge.count_typed_of_volumeStep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:30:02.231199+00:00
-- url     : https://prove2.me/theorems/6cf9f32b-e066-5b7e-9111-131cb4314902
-- title:
--   Count Bridge: count typed of volume Step
-- statement:
--   The Count Bridge construction uses the count typed of volume Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountTypedOfVolumeStep.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CountTypedOfVolumeStep.lean#L12-L19

import Mathlib
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_06.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryAutomorphicCountingUnbundledStatement
import Definitions.hex_07.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryAutomorphicCountingOfCompactDualVolumeRatStatement
import Definitions.hex_5f.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountTypedOfVolumeStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.PlaceDegreeData
open GlobalTheory GlobalTheory.CountBridge

theorem GlobalTheory.CountBridge.count_typed_of_volumeStep :
    GlobalTheory.FlagMeas.VolumeStep → ∀ A : ℝ, ∃ (n₀ : ℕ) (C₀ : ℝ), 0 ≤ C₀ ∧ ∀ n₁ ≥ n₀, ∀ C ≥ C₀,
      ∀ D : Formalism.BasicNotions.D7, Formalism.MainNotions.PlaceDegreeData.PointsLemma D n₁ A C (1 / 16) (1 / 16) := by sorry
