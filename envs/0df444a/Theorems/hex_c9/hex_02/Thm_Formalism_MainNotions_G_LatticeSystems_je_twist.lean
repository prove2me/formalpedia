-- Prove2me | Theorems.hex_c9.hex_02.Thm_Formalism_MainNotions_G_LatticeSystems_je_twist
-- name    : Formalism.MainNotions.G.LatticeSystems.je_twist
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:33:50.931053+00:00
-- url     : https://prove2.me/theorems/c902dc17-1c53-5f38-a179-6d11da6a0ceb
-- title:
--   Lattice Systems: je twist
-- statement:
--   The Lattice Systems construction uses the je twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3003-L3008
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3003-L3008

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

theorem Formalism.MainNotions.G.LatticeSystems.je_twist (G : GAtP p) (v : Fin G.P.nV) (A : GL (Fin (G.P.m + 1)) (G.P.Qq v)) (s : Fin (G.P.n' v))
    (x : Fin (G.P.m + 1) → G.P.Qq v) :
    twistVec (G.P.ι v) (G.P.σ v) s.val (nt_phi (G.P.W v) A x) =
      (je_g G v A s).mulVec (twistVec (G.P.ι v) (G.P.σ v) s.val x) := by sorry
