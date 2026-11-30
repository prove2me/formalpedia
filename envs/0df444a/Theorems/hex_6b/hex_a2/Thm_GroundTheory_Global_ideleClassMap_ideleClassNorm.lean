-- Prove2me | Theorems.hex_6b.hex_a2.Thm_GroundTheory_Global_ideleClassMap_ideleClassNorm
-- name    : GroundTheory.Global.ideleClassMap_ideleClassNorm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:44:54.829401+00:00
-- url     : https://prove2.me/theorems/6ba2f86a-0603-5056-8772-d458ce632c24
-- title:
--   Global: idele Class Map idele Class Norm
-- statement:
--   The Global construction uses the idele Class Map idele Class Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Action.lean#L267-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Action.lean#L267-L270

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
variable [IsGalois K L]

theorem GroundTheory.Global.ideleClassMap_ideleClassNorm (c : IdeleClassGroup L) :
    ideleClassMap K L (ideleClassNorm K L c) = ∏ σ : L ≃ₐ[K] L, σ • c := by sorry
