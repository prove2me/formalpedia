-- Prove2me | Theorems.hex_99.hex_ac.Thm_Formalism_MainNotions_G_LatticeSystems_js_smul_upd
-- name    : Formalism.MainNotions.G.LatticeSystems.js_smul_upd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:48:26.869503+00:00
-- url     : https://prove2.me/theorems/99ac74f5-cf3d-5221-8088-bb2b8e7d2495
-- title:
--   Lattice Systems: js smul upd
-- statement:
--   The Lattice Systems construction uses the js smul upd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3307-L3310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3307-L3310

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

theorem Formalism.MainNotions.G.LatticeSystems.js_smul_upd (G : GAtP p) (i : G.comp) (γ : (G.lev i).Γ) (v : Fin G.P.nV) (L : G.P.Tup) (A : Lat G v) :
    (G.lev i).smul γ (upd G L v A) =
      upd G ((G.lev i).smul γ L) v (A.map (nt_phi (G.P.W v) ((G.lev i).act v γ))) := by sorry
