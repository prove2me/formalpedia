-- Prove2me | Theorems.hex_4b.hex_72.Thm_Formalism_IndefR_Bridge_adInner_ipOn
-- name    : Formalism.IndefR.Bridge.adInner_ipOn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:56:59.946158+00:00
-- url     : https://prove2.me/theorems/4b724473-cc9f-5937-86bf-3832a445044d
-- title:
--   Bridge: ad Inner ip On
-- statement:
--   The Bridge construction uses the ad Inner ip On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/BridgeLemmas.lean#L480-L486
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/BridgeLemmas.lean#L480-L486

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
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Bridge
variable {G Γ : Type} [Group G] [Group Γ] {ι : Γ →* G}
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {ρ : Γ →* Module.End ℂ W} {J : Subgroup G} {χ : J →* ℂˣ}
variable {I : Type} [Fintype I] {y : I → G}

theorem Formalism.IndefR.Bridge.adInner_ipOn (hy : IsReps ι J y) (hst : ∀ i, Nat.card (stab ι J (y i)) ≠ 0)
    [FiniteDimensional ℂ W] : IPOnG (AdForms ι ρ J χ) (adInner ι J y) := by sorry
