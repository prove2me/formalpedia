-- Prove2me | Theorems.hex_d4.hex_d4.Thm_GlobalTheory_EmbThroughCompletion_norm_lt_one_iff
-- name    : GlobalTheory.EmbThroughCompletion.norm_lt_one_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:03:54.503443+00:00
-- url     : https://prove2.me/theorems/d4d4e6f8-b27a-562f-bdcb-f215df7afe7f
-- title:
--   Emb Through Completion: norm lt one iff
-- statement:
--   The Emb Through Completion construction uses the norm lt one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPlaceEmb.lean#L28-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPlaceEmb.lean#L28-L55

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_87.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerRankVanishing
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.LengthValuationTwists
open GlobalTheory GlobalTheory.EmbThroughCompletion
variable {E C : Type} [Field E] [NumberField E] [NormedField C] [IsUltrametricDist C]

theorem GlobalTheory.EmbThroughCompletion.norm_lt_one_iff (v : HeightOneSpectrum (𝓞 E)) (a b : E →+* C)
    (ha : ∀ x : 𝓞 E, ‖a (x : E)‖ < 1 ↔ x ∈ v.asIdeal) (hb : ∀ x : 𝓞 E, ‖b (x : E)‖ < 1 ↔ x ∈ v.asIdeal)
    (x : E) : ‖a x‖ < 1 ↔ ‖b x‖ < 1 := by sorry
