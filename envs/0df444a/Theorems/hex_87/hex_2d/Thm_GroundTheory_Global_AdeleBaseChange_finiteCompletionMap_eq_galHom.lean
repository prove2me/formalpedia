-- Prove2me | Theorems.hex_87.hex_2d.Thm_GroundTheory_Global_AdeleBaseChange_finiteCompletionMap_eq_galHom
-- name    : GroundTheory.Global.AdeleBaseChange.finiteCompletionMap_eq_galHom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:58:57.154808+00:00
-- url     : https://prove2.me/theorems/872dd124-5f9a-5ade-a1dc-c57e947544c8
-- title:
--   Adele Base Change: finite Completion Map eq gal Hom
-- statement:
--   The Adele Base Change construction uses the finite Completion Map eq gal Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/Places.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/Places.lean#L18-L26

import Mathlib
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
import Definitions.hex_74.hex_af.Def_GroundTheory_GlobalFields_IdeleGroups_StandardOpenEquiv
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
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
open GroundTheory.Global.AdeleBaseChange
omit [NumberField K]

theorem GroundTheory.Global.AdeleBaseChange.finiteCompletionMap_eq_galHom (σ : L ≃ₐ[K] L) (w' : HeightOneSpectrum (𝓞 L))
    (h : w' = σ • comapPrime (σ : L ≃+* L) w') :
    finiteCompletionMap (σ : L ≃+* L) w' = galHom σ (comapPrime (σ : L ≃+* L) w') w' h := by sorry
