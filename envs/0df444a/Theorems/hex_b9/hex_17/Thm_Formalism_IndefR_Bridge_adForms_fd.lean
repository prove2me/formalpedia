-- Prove2me | Theorems.hex_b9.hex_17.Thm_Formalism_IndefR_Bridge_adForms_fd
-- name    : Formalism.IndefR.Bridge.adForms_fd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:59:58.730154+00:00
-- url     : https://prove2.me/theorems/b9172185-dd0b-5309-a26b-86a8b1357312
-- title:
--   Bridge: ad Forms fd
-- statement:
--   The Bridge construction uses the ad Forms fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/BridgeLemmas.lean#L442-L443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/BridgeLemmas.lean#L442-L443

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

theorem Formalism.IndefR.Bridge.adForms_fd (hy : IsReps ι J y) [FiniteDimensional ℂ W] :
    FiniteDimensional ℂ (AdForms ι ρ J χ) := by sorry
