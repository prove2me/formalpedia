-- Prove2me | Theorems.hex_d8.hex_db.Thm_Formalism_MainNotions_G_LatticeSystems_lb_edgeLat_of_basis
-- name    : Formalism.MainNotions.G.LatticeSystems.lb_edgeLat_of_basis
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:13:00.005281+00:00
-- url     : https://prove2.me/theorems/d8db0ae1-ffcc-4730-84e9-abccb9de0b04
-- title:
--   Lattice Systems: lb edge Lat of basis
-- statement:
--   The Lattice Systems construction uses the lb edge Lat of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1878-L1975
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1878-L1975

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

theorem Formalism.MainNotions.G.LatticeSystems.lb_edgeLat_of_basis (G : GAtP p) (v : Fin G.P.nV) (hB : RestEdgeBasis G v) : RestEdgeLat G v := by sorry
