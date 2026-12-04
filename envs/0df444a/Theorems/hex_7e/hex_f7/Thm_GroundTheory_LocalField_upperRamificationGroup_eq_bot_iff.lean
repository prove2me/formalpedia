-- Prove2me | Theorems.hex_7e.hex_f7.Thm_GroundTheory_LocalField_upperRamificationGroup_eq_bot_iff
-- name    : GroundTheory.LocalField.upperRamificationGroup_eq_bot_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:24:14.247419+00:00
-- url     : https://prove2.me/theorems/7ef72ff0-af98-58d6-adb1-f7a72c85dae0
-- title:
--   Local Field: upper Ramification Group eq bot iff
-- statement:
--   The Local Field construction uses the upper Ramification Group eq bot iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorMatch.lean#L56-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorMatch.lean#L56-L78

import Mathlib
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
variable (L : IntermediateField K Ω) [FiniteDimensional K L] [IsAbelianGalois K L]

theorem GroundTheory.LocalField.upperRamificationGroup_eq_bot_iff (hL : L ≠ ⊥) (v : ℝ) :
    upperRamificationGroup K L v = ⊥ ↔ (conductor L : ℝ) - 1 < v := by sorry
