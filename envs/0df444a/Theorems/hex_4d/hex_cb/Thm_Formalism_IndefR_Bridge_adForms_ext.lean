-- Prove2me | Theorems.hex_4d.hex_cb.Thm_Formalism_IndefR_Bridge_adForms_ext
-- name    : Formalism.IndefR.Bridge.adForms_ext
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:15:42.660157+00:00
-- url     : https://prove2.me/theorems/4dcb0ca2-4710-5075-bb0c-808abe43f9a6
-- title:
--   Bridge: ad Forms ext
-- statement:
--   The Bridge construction uses the ad Forms ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/BridgeLemmas.lean#L424-L430
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/BridgeLemmas.lean#L424-L430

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

theorem Formalism.IndefR.Bridge.adForms_ext (hy : IsReps ι J y) {F F' : G → W} (hF : F ∈ AdForms ι ρ J χ)
    (hF' : F' ∈ AdForms ι ρ J χ) (h : ∀ i, F (y i) = F' (y i)) : F = F' := by sorry
