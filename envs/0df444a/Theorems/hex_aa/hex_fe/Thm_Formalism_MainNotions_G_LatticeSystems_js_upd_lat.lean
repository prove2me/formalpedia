-- Prove2me | Theorems.hex_aa.hex_fe.Thm_Formalism_MainNotions_G_LatticeSystems_js_upd_lat
-- name    : Formalism.MainNotions.G.LatticeSystems.js_upd_lat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:48:28.546303+00:00
-- url     : https://prove2.me/theorems/aafe7bff-7257-5f7c-a464-aab7a164d211
-- title:
--   Lattice Systems: js upd lat
-- statement:
--   The Lattice Systems construction uses the js upd lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3312-L3320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3312-L3320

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

theorem Formalism.MainNotions.G.LatticeSystems.js_upd_lat (G : GAtP p) (L : G.P.Tup) (hL : G.P.IsLatTup L) (v : Fin G.P.nV) (A : Lat G v)
    (hA : IsLattice (G.P.W v) A) : G.P.IsLatTup (upd G L v A) := by sorry
