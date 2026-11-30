-- Prove2me | Theorems.hex_da.hex_17.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi_natCast
-- name    : GroundTheory.LocalField.upperRamificationGroup_herbrandPhi_natCast
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:31:46.698345+00:00
-- url     : https://prove2.me/theorems/da17d38c-185d-5a47-bf0d-a37e488d50eb
-- title:
--   Local Field: upper Ramification Group herbrand Phi nat Cast
-- statement:
--   The Local Field construction uses the upper Ramification Group herbrand Phi nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorAbelian.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorAbelian.lean#L46-L48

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

theorem GroundTheory.LocalField.upperRamificationGroup_herbrandPhi_natCast (j : ℕ) :
    upperRamificationGroup K L (herbrandPhi K L j) = lowerRamificationGroup K L j := by sorry
