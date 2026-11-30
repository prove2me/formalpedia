-- Prove2me | Theorems.hex_50.hex_d5.Thm_GlobalTheory_EmbThroughCompletion_exists_conj
-- name    : GlobalTheory.EmbThroughCompletion.exists_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:07:32.040952+00:00
-- url     : https://prove2.me/theorems/50d5ae9d-7cea-5d82-b6c7-bdd3be6453a9
-- title:
--   Emb Through Completion: exists conj
-- statement:
--   The Emb Through Completion construction uses the exists conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPlaceEmb.lean#L137-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPlaceEmb.lean#L137-L149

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
variable {l : ℕ} [Fact l.Prime]
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.EmbThroughCompletion.exists_conj (a b : E →+* PadicAlgCl l) (h : ∀ x, ‖a x‖ < 1 ↔ ‖b x‖ < 1) :
    ∃ g : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l, ∀ x, g (a x) = b x := by sorry
