-- Prove2me | Theorems.hex_a1.hex_d5.Thm_Formalism_IndefR_Bridge_mem_stab_translate
-- name    : Formalism.IndefR.Bridge.mem_stab_translate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:01:05.687377+00:00
-- url     : https://prove2.me/theorems/a1d5efdd-0779-5b6d-ad7a-96928adbe7cb
-- title:
--   Bridge: mem stab translate
-- statement:
--   The Bridge construction uses the mem stab translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/BridgeLemmas.lean#L332-L345
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/BridgeLemmas.lean#L332-L345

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

theorem Formalism.IndefR.Bridge.mem_stab_translate (J : Subgroup G) (y : G) (γ : Γ) (k : J) (δ : Γ) :
    δ ∈ stab ι J (ι γ * y * k) ↔ γ⁻¹ * δ * γ ∈ stab ι J y := by sorry
