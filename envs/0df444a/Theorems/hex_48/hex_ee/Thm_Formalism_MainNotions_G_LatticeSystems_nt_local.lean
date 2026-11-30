-- Prove2me | Theorems.hex_48.hex_ee.Thm_Formalism_MainNotions_G_LatticeSystems_nt_local
-- name    : Formalism.MainNotions.G.LatticeSystems.nt_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:33:48.851081+00:00
-- url     : https://prove2.me/theorems/48eee49b-cf70-5bd5-907c-8be7b3ab04d5
-- title:
--   Lattice Systems: nt local
-- statement:
--   The Lattice Systems construction uses the nt local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L954-L975
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L954-L975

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

theorem Formalism.MainNotions.G.LatticeSystems.nt_local (G : GAtP p) (v : Fin G.P.nV) (tv : ℕ) (e : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1))
    (he : IsEdge p (G.P.n' v) G.P.r e)
    (z : MvPolynomial (Fin (G.P.n' v) × (Fin (G.P.m + 1) × Fin (G.P.m + 1))) G.Kf)
    (hz : z ∈ piLattice₂ G v tv Slot.ball e.src) :
    ((p : G.Kf) ^ G.P.ArV v) • z ∈ piLattice₂ G v tv Slot.dual e.tgt := by sorry
