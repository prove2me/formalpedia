-- Prove2me | Theorems.hex_b1.hex_d6.Thm_Formalism_IndefR_Bridge_adInner_add_left
-- name    : Formalism.IndefR.Bridge.adInner_add_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:00:20.440795+00:00
-- url     : https://prove2.me/theorems/b1d60221-c231-5284-b2c8-c0950c8381f0
-- title:
--   Bridge: ad Inner add left
-- statement:
--   The Bridge construction uses the ad Inner add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/BridgeLemmas.lean#L445-L447
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/BridgeLemmas.lean#L445-L447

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

theorem Formalism.IndefR.Bridge.adInner_add_left (F F' F'' : G → W) :
    adInner ι J y (F + F') F'' = adInner ι J y F F'' + adInner ι J y F' F'' := by sorry
