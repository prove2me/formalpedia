-- Prove2me | Theorems.hex_bb.hex_78.Thm_Formalism_IndefR_Bridge_card_stab_translate
-- name    : Formalism.IndefR.Bridge.card_stab_translate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:00:46.533296+00:00
-- url     : https://prove2.me/theorems/bb7863b5-2d86-54e1-86cb-384c40c98529
-- title:
--   Bridge: card stab translate
-- statement:
--   The Bridge construction uses the card stab translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/BridgeLemmas.lean#L347-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/BridgeLemmas.lean#L347-L353

import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Bridge
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem Formalism.IndefR.Bridge.card_stab_translate (J : Subgroup G) (y : G) (γ : Γ) (k : J) :
    Nat.card (stab ι J (ι γ * y * k)) = Nat.card (stab ι J y) := by sorry
