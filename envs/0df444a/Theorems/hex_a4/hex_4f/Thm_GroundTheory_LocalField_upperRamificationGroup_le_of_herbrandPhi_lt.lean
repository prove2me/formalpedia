-- Prove2me | Theorems.hex_a4.hex_4f.Thm_GroundTheory_LocalField_upperRamificationGroup_le_of_herbrandPhi_lt
-- name    : GroundTheory.LocalField.upperRamificationGroup_le_of_herbrandPhi_lt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:31:52.484679+00:00
-- url     : https://prove2.me/theorems/a44fb611-596f-5eca-8207-d79458a3f078
-- title:
--   Local Field: upper Ramification Group le of herbrand Phi lt
-- statement:
--   The Local Field construction uses the upper Ramification Group le of herbrand Phi lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorAbelian.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorAbelian.lean#L36-L42

import Mathlib
import Definitions.hex_59.hex_2f.Def_GroundTheory_LocalFields_ArtinConductorInduced
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
import Definitions.hex_99.hex_65.Def_GroundTheory_LocalFields_ArtinConductorAbelian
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
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L]
omit [IsGalois K L]

theorem GroundTheory.LocalField.upperRamificationGroup_le_of_herbrandPhi_lt {j : ℕ} {w : ℝ} (hw : herbrandPhi K L j < w) :
    upperRamificationGroup K L w ≤ lowerRamificationGroup K L ((j : ℤ) + 1) := by sorry
