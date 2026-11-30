-- Prove2me | Theorems.hex_ae.hex_1e.Thm_GlobalTheory_Mass_Model_card_fibre_mul
-- name    : GlobalTheory.Mass.Model.card_fibre_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:42:28.337565+00:00
-- url     : https://prove2.me/theorems/ae1e1b51-f170-57de-ae96-e38f719dbd88
-- title:
--   Model: card fibre mul
-- statement:
--   The Model construction uses the card fibre mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassBotBotOfInfinite.lean#L14-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassBotBotOfInfinite.lean#L14-L68

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_c2.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassBotBotOfInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.Model
variable {G : Type} [Group G] {Γ K K' : Subgroup G}

theorem GlobalTheory.Mass.Model.card_fibre_mul (hle : K' ≤ K) (g : G) (k : K) :
    Nat.card {t : K ⧸ K'.subgroupOf K //
        (DoubleCoset.mk Γ K' (g * (t.out : K)) : ClassSet Γ K') = DoubleCoset.mk Γ K' (g * k)} *
      Nat.card (stabAt Γ K' (g * k)) = Nat.card (stabAt Γ K g) := by sorry
