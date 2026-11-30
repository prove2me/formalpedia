-- Prove2me | Theorems.hex_83.hex_ad.Thm_GroundTheory_Global_AdeleBaseChange_isUnit_det_conjugates
-- name    : GroundTheory.Global.AdeleBaseChange.isUnit_det_conjugates
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:45:41.894733+00:00
-- url     : https://prove2.me/theorems/83ad4abe-aacd-5b73-a8f1-d11f4e85c82b
-- title:
--   Adele Base Change: is Unit det conjugates
-- statement:
--   The Adele Base Change construction uses the is Unit det conjugates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Action.lean#L55-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Action.lean#L55-L70

import Mathlib
import Definitions.hex_02.hex_1e.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField Topology AdeleBaseChange
open scoped NumberField.AdeleRing
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.AdeleBaseChange
variable [IsGalois K L]
open Classical

theorem GroundTheory.Global.AdeleBaseChange.isUnit_det_conjugates (b : Module.Basis (L ≃ₐ[K] L) K L) :
    IsUnit (Matrix.of fun σ τ : L ≃ₐ[K] L ↦ σ (b τ)).det := by sorry
