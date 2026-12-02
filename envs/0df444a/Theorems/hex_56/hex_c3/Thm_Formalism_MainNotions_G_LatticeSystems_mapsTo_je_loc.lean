-- Prove2me | Theorems.hex_56.hex_c3.Thm_Formalism_MainNotions_G_LatticeSystems_mapsTo_je_loc
-- name    : Formalism.MainNotions.G.LatticeSystems.mapsTo_je_loc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:51:46.229672+00:00
-- url     : https://prove2.me/theorems/56c34212-3d06-4f9f-99a6-b86c90a2c18c
-- title:
--   Lattice Systems: maps To je loc
-- statement:
--   The Lattice Systems construction uses the maps To je loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3099-L3137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3099-L3137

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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.G0
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.mapsTo_je_loc (G : GAtP p) (v : Fin G.P.nV) (tv : ℕ) (s : Slot) (A : GL (Fin (G.P.m + 1)) (G.P.Qq v))
    (Lv : Lat G v) (hLv : IsLattice (G.P.W v) Lv) (z : Pol G v) (hz : z ∈ piLattice₂ G v tv s Lv) :
    je_loc G v A z ∈ piLattice₂ G v tv s (Lv.map (nt_phi (G.P.W v) A)) := by sorry
