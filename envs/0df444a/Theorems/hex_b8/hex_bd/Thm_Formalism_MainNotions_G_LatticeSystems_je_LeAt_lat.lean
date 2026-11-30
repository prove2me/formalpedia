-- Prove2me | Theorems.hex_b8.hex_bd.Thm_Formalism_MainNotions_G_LatticeSystems_je_LeAt_lat
-- name    : Formalism.MainNotions.G.LatticeSystems.je_LeAt_lat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:16:03.331884+00:00
-- url     : https://prove2.me/theorems/b8bde33f-7fc5-45ea-8e2d-e4b1f0f6378a
-- title:
--   Lattice Systems: je Le At lat
-- statement:
--   The Lattice Systems construction uses the je Le At lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3043-L3048
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3043-L3048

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

theorem Formalism.MainNotions.G.LatticeSystems.je_LeAt_lat (G : GAtP p) (v : Fin G.P.nV) (s : ℕ) (e : Edge (G.P.W v) (G.P.Qq v) (G.P.m + 1))
    (he : IsEdge p (G.P.n' v) G.P.r e) : IsLattice G.O (LeAt p (G.P.ι v) (G.P.σ v) G.P.w s e) := by sorry
