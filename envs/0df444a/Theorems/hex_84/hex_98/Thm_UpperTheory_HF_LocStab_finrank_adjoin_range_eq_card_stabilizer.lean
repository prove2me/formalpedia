-- Prove2me | Theorems.hex_84.hex_98.Thm_UpperTheory_HF_LocStab_finrank_adjoin_range_eq_card_stabilizer
-- name    : UpperTheory.HF.LocStab.finrank_adjoin_range_eq_card_stabilizer
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:07:49.536531+00:00
-- url     : https://prove2.me/theorems/8498ea6f-bc91-4615-888e-362cb1b2ea75
-- title:
--   Loc Stab: finrank adjoin range eq card stabilizer
-- statement:
--   The Loc Stab construction uses the finrank adjoin range eq card stabilizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/LocStab.lean#L249-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/LocStab.lean#L249-L277

import Mathlib
import Definitions.hex_36.hex_50.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LocStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Pointwise
open UpperTheory UpperTheory.HF UpperTheory.HF.LocStab
open Polynomial
variable {E : Type} [Field E] [NumberField E]
variable {l : ℕ} [Fact l.Prime]

theorem UpperTheory.HF.LocStab.finrank_adjoin_range_eq_card_stabilizer :
    ∀ (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [NumberField E] (c : E →+* PadicAlgCl l)
      [IsGalois ℚ E] (v : HeightOneSpectrum (𝓞 E)),
      (∀ x : 𝓞 E, x ∈ v.asIdeal ↔ ‖c (x : E)‖ < 1) →
      Module.finrank ℚ_[l] (IntermediateField.adjoin ℚ_[l] (Set.range c)) =
        Nat.card (MulAction.stabilizer (E ≃ₐ[ℚ] E) v.asIdeal) := by sorry
