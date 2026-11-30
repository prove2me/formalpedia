-- Prove2me | Theorems.hex_d4.hex_df.Thm_GlobalTheory_GenericOrder_card_BQ_le
-- name    : GlobalTheory.GenericOrder.card_BQ_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:32:09.058648+00:00
-- url     : https://prove2.me/theorems/d4dfb99d-e9cb-53a7-89ba-8d18ae1cf180
-- title:
--   Generic Order: card BQ le
-- statement:
--   The Generic Order construction uses the card BQ le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLeOfSpan.lean#L141-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLeOfSpan.lean#L141-L174

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_b6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLeOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S.Lat
open scoped Classical
open GlobalTheory GlobalTheory.GenericOrder

theorem GlobalTheory.GenericOrder.card_BQ_le : ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (r : ℕ) (Λ : Submodule (𝓞 E) S.V) (g : ℕ) (T T' : E) (F : LFlag S r T) (F' : LFlag S r T'), g ≠ 0 → Submodule.IsLattice E Λ → IsLift Λ F → IsLift Λ F' → (∀ b, frame F b ∈ Λ) → (∀ b, frame F' b ∈ Λ) → IsGeneric Λ g F F' → (Nat.card (BQ Λ F F') : ℝ) ≤ NE (E := E) g ^ (r + 1) := by sorry
