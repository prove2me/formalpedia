-- Prove2me | Theorems.hex_d4.hex_83.Thm_Formalism_MainNotions_G_LatticeSystems_jm_sub_basis
-- name    : Formalism.MainNotions.G.LatticeSystems.jm_sub_basis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:48:16.813448+00:00
-- url     : https://prove2.me/theorems/d483f7d8-6915-5928-acd5-008cabac3555
-- title:
--   Lattice Systems: jm sub basis
-- statement:
--   The Lattice Systems construction uses the jm sub basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3673-L3689
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L3673-L3689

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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.GradedWeylDivisibility
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.jm_sub_basis {O Kf X : Type} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup X] [Module Kf X]
    [Module O X] [IsScalarTower O Kf X] {I : Type} (Pf : I → X) (hli : LinearIndependent Kf Pf)
    (Vs : Submodule Kf X) (hsp : Submodule.span Kf (Set.range Pf) = Vs)
    (A : Submodule O X) (hA : Submodule.span O (Set.range Pf) = A) :
    ∃ b0 : Module.Basis I Kf Vs,
      A.comap (Vs.subtype.restrictScalars O) = Submodule.span O (Set.range b0) := by sorry
