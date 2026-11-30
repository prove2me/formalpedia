-- Prove2me | Theorems.hex_8f.hex_7b.Thm_Formalism_MainNotions_G_LatticeSystems_jd_Orb_trans
-- name    : Formalism.MainNotions.G.LatticeSystems.jd_Orb_trans
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:33:31.366336+00:00
-- url     : https://prove2.me/theorems/8f7be569-49b1-5362-a633-63311f994813
-- title:
--   Lattice Systems: jd Orb trans
-- statement:
--   The Lattice Systems construction uses the jd Orb trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2798-L2802
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2798-L2802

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

theorem Formalism.MainNotions.G.LatticeSystems.jd_Orb_trans (G : GAtP p) (i : G.comp) {L L' L'' : G.P.Tup} (h : jd_Orb G i L L')
    (h' : jd_Orb G i L' L'') : jd_Orb G i L L'' := by sorry
