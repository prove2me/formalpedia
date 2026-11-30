-- Prove2me | Theorems.hex_56.hex_22.Thm_Formalism_MainNotions_G_LatticeSystems_latSys_base
-- name    : Formalism.MainNotions.G.LatticeSystems.latSys_base
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:35:27.819079+00:00
-- url     : https://prove2.me/theorems/5622e7a7-1b83-5067-ad80-34fff207fc1e
-- title:
--   Lattice Systems: lat Sys base
-- statement:
--   The Lattice Systems construction uses the lat Sys base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L712-L712
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L712-L712

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.latSys_base (G : GAtP p) (t : Fin G.P.nV → ℕ) : latSys G t (fun _ => Slot.base) = G.Mna := by sorry
