-- Prove2me | Theorems.hex_bb.hex_52.Thm_GroundTheory_Global_IdeleGroup_sIdelesToProduct_smul
-- name    : GroundTheory.Global.IdeleGroup.sIdelesToProduct_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:35:52.486891+00:00
-- url     : https://prove2.me/theorems/bb52e83d-5ffe-5628-ada6-b9bfe0261594
-- title:
--   Idele Group: s Ideles To Product smul
-- statement:
--   The Idele Group construction uses the s Ideles To Product smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/Decomposition.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/Decomposition.lean#L60-L70

import Mathlib
import Definitions.hex_9c.hex_c1.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_InfinitePlaces
import Definitions.hex_c7.hex_6b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_IntegerUnits
import Definitions.hex_cc.hex_8b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Decomposition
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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AdeleBaseChange SemiLocal
open scoped NumberField.AdeleRing RestrictedProduct
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.IdeleGroup
variable (S : Set (HeightOneSpectrum (𝓞 K)))

theorem GroundTheory.Global.IdeleGroup.sIdelesToProduct_smul (σ : L ≃ₐ[K] L) (x : sIdeles (placesAbove L S)) :
    sIdelesToProduct S (σ • x) = σ • sIdelesToProduct S x := by sorry
