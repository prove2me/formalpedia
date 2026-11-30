-- Prove2me | Theorems.hex_5b.hex_4c.Thm_Formalism_MainNotions_G_LatticeSystems_jr_loc
-- name    : Formalism.MainNotions.G.LatticeSystems.jr_loc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:34:07.850751+00:00
-- url     : https://prove2.me/theorems/5b4c90ce-4334-5298-a782-aeb494be5d88
-- title:
--   Lattice Systems: jr loc
-- statement:
--   The Lattice Systems construction uses the jr loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L4088-L4112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L4088-L4112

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

theorem Formalism.MainNotions.G.LatticeSystems.jr_loc (G : GAtP p) (v : Fin G.P.nV) (Lv : Lat G v) (hLv : IsLattice (G.P.W v) Lv) :
    ∃ B : ∀ s : Fin (G.P.n' v), jr_I G v s → MvPolynomial (Fin (G.P.m + 1) × Fin (G.P.m + 1)) G.Kf,
      (∀ s, LinearIndependent G.Kf (B s)) ∧
      (∀ s, Submodule.span G.Kf (Set.range (B s)) =
        dualWeyl G.Kf (G.P.m + 1) (G.P.m + 1) (nuOf (lamAt (G.P.lam0 v) s))) ∧
      Submodule.span G.O (Set.range fun i : (∀ s, jr_I G v s) => ∏ s, blockEmb G.Kf s (B s (i s))) =
        Hten G.O (G.P.lam0 v) (fun s => extO G.O (G.P.ι v) (G.P.σ v) s.val Lv) := by sorry
