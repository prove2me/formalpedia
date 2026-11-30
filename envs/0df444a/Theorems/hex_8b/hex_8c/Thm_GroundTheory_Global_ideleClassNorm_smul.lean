-- Prove2me | Theorems.hex_8b.hex_8c.Thm_GroundTheory_Global_ideleClassNorm_smul
-- name    : GroundTheory.Global.ideleClassNorm_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:44:46.728677+00:00
-- url     : https://prove2.me/theorems/8b8c47a9-9d8f-47b6-831a-72c064eea37e
-- title:
--   Global: idele Class Norm smul
-- statement:
--   The Global construction uses the idele Class Norm smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Action.lean#L258-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Action.lean#L258-L261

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

theorem GroundTheory.Global.ideleClassNorm_smul (σ : L ≃ₐ[K] L) (c : IdeleClassGroup L) :
    ideleClassNorm K L (σ • c) = ideleClassNorm K L c := by sorry
