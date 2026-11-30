-- Prove2me | Theorems.hex_89.hex_f0.Thm_GroundTheory_Global_IdeleGroup_sIdelesEquivProduct_smul
-- name    : GroundTheory.Global.IdeleGroup.sIdelesEquivProduct_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:40:34.750283+00:00
-- url     : https://prove2.me/theorems/89f01af1-61df-459e-bc16-d4c750e1df27
-- title:
--   Idele Group: s Ideles Equiv Product smul
-- statement:
--   The Idele Group construction uses the s Ideles Equiv Product smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/Decomposition.lean#L188-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/Decomposition.lean#L188-L190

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
variable {S}
variable (S)

theorem GroundTheory.Global.IdeleGroup.sIdelesEquivProduct_smul (hS : S.Finite) (σ : L ≃ₐ[K] L) (x : sIdeles (placesAbove L S)) :
    sIdelesEquivProduct S hS (σ • x) = σ • sIdelesEquivProduct S hS x := by sorry
