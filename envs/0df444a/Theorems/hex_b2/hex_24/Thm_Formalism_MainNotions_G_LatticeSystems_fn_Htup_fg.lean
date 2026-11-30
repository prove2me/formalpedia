-- Prove2me | Theorems.hex_b2.hex_24.Thm_Formalism_MainNotions_G_LatticeSystems_fn_Htup_fg
-- name    : Formalism.MainNotions.G.LatticeSystems.fn_Htup_fg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:53:47.567456+00:00
-- url     : https://prove2.me/theorems/b2249b98-9a91-48f8-8121-32e68bae3e52
-- title:
--   Lattice Systems: fn Htup fg
-- statement:
--   The Lattice Systems construction uses the fn Htup fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2289-L2297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2289-L2297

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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.fn_Htup_fg (G : GAtP p) (L : G.P.Tup) (hL : G.P.IsLatTup L) :
    ∃ N : Submodule G.O G.P.Xsp, N.FG ∧ G.P.Htup L ≤ N := by sorry
