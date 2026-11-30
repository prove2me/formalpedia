-- Prove2me | Theorems.hex_4f.hex_f4.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedAbove_snd_of_not
-- name    : GroundTheory.Global.IdeleGroup.coe_finiteEmbedAbove_snd_of_not
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:56:22.489653+00:00
-- url     : https://prove2.me/theorems/4ff43f75-b681-4c38-9c34-36e103a4f780
-- title:
--   Idele Group: coe finite Embed Above snd of not
-- statement:
--   The Idele Group construction uses the coe finite Embed Above snd of not property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/Places.lean#L127-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleGroups/Places.lean#L127-L130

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
open GroundTheory.Global.IdeleGroup
variable (v : HeightOneSpectrum (𝓞 K))

theorem GroundTheory.Global.IdeleGroup.coe_finiteEmbedAbove_snd_of_not (y : (w : PlacesOver L v) → (w.1.adicCompletion L)ˣ)
    {w : HeightOneSpectrum (𝓞 L)} (h : ¬ w.asIdeal.LiesOver v.asIdeal) :
    ((finiteEmbedAbove v y : IdeleGroup L) : 𝔸[L]).2 w = 1 := by sorry
