-- Prove2me | Theorems.hex_8e.hex_54.Thm_GlobalTheory_LocStab_finrank_adjoin_range_eq_card_stabilizer
-- name    : GlobalTheory.LocStab.finrank_adjoin_range_eq_card_stabilizer
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:40:58.845262+00:00
-- url     : https://prove2.me/theorems/8e54ab83-4f2b-54a0-9b9e-303bf657e70d
-- title:
--   Loc Stab: finrank adjoin range eq card stabilizer
-- statement:
--   The Loc Stab construction uses the finrank adjoin range eq card stabilizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FinrankLocalFieldEqCardDecompositionGroup.lean#L290-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FinrankLocalFieldEqCardDecompositionGroup.lean#L290-L318

import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_49.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankLocalFieldEqCardDecompositionGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.N
open scoped Pointwise
open GlobalTheory GlobalTheory.LocStab
open Polynomial
variable {E : Type} [Field E] [NumberField E]
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.LocStab.finrank_adjoin_range_eq_card_stabilizer :
    ∀ (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [NumberField E] (c : E →+* PadicAlgCl l)
      [IsGalois ℚ E] (v : HeightOneSpectrum (𝓞 E)),
      (∀ x : 𝓞 E, x ∈ v.asIdeal ↔ ‖c (x : E)‖ < 1) →
      Module.finrank ℚ_[l] (IntermediateField.adjoin ℚ_[l] (Set.range c)) =
        Nat.card (MulAction.stabilizer (E ≃ₐ[ℚ] E) v.asIdeal) := by sorry
