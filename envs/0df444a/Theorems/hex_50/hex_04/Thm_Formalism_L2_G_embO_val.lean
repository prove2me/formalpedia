-- Prove2me | Theorems.hex_50.hex_04.Thm_Formalism_L2_G_embO_val
-- name    : Formalism.L2.G.embO_val
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:18:02.608074+00:00
-- url     : https://prove2.me/theorems/5004e032-3e8f-5ed1-aa59-deb32a2a9d7e
-- title:
--   G: emb O val
-- statement:
--   The G construction uses the emb O val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/CharZeroWittQuadratic.lean#L114-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/CharZeroWittQuadratic.lean#L114-L114

import Definitions.hex_55.hex_25.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_GoodRingWittExtension
import Definitions.hex_4a.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IsLocalRingOfComplete
import Definitions.hex_fb.hex_3d.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_StdSubPlacesConst
import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.G Formalism.BasicNotions.Examples₂ IsLocalRing IntermediateField
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)
open NumberField IsDedekindDomain
variable {p n} {LL : Type} [Field LL] [NumberField LL] (τ : LL →+* Om p n)

theorem Formalism.L2.G.embO_val (x : 𝓞 LL) : ((embO τ x : Ot τ) : Lt τ) = embL τ (x : LL) := by sorry
