-- Prove2me | Theorems.hex_6f.hex_c3.Thm_Formalism_MainNotions_G_LatticeSystems_js_free
-- name    : Formalism.MainNotions.G.LatticeSystems.js_free
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:48:26.191123+00:00
-- url     : https://prove2.me/theorems/6fc317f8-1ece-5671-a934-76cd872b295d
-- title:
--   Lattice Systems: js free
-- statement:
--   The Lattice Systems construction uses the js free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3290-L3295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3290-L3295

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

theorem Formalism.MainNotions.G.LatticeSystems.js_free (G : GAtP p) (h1 : G.TrivStab) (i : G.comp) (a b : (G.lev i).Γ) (L : G.P.Tup)
    (hL : G.P.IsLatTup L) (h : (G.lev i).smul a L = (G.lev i).smul b L) : a = b := by sorry
