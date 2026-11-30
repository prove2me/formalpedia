-- Prove2me | Theorems.hex_99.hex_46.Thm_Formalism_MainNotions_G_LatticeSystems_nt_lat_map
-- name    : Formalism.MainNotions.G.LatticeSystems.nt_lat_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:58:47.922816+00:00
-- url     : https://prove2.me/theorems/9946ce34-dd9f-4f19-8c57-bf46bfce5443
-- title:
--   Lattice Systems: nt lat map
-- statement:
--   The Lattice Systems construction uses the nt lat map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1129-L1137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1129-L1137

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
variable {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq] {k : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.nt_lat_map (g : GL (Fin k) Qq) (A : Submodule W (Fin k → Qq)) (hA : IsLattice W A) :
    IsLattice W (A.map (nt_phi W g)) := by sorry
