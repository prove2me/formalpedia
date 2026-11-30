-- Prove2me | Theorems.hex_b9.hex_a6.Thm_Formalism_MainNotions_G_LatticeSystems_la_refl_sub
-- name    : Formalism.MainNotions.G.LatticeSystems.la_refl_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:50:35.433462+00:00
-- url     : https://prove2.me/theorems/b9a6a9fe-1775-4e70-a353-21eea9f22732
-- title:
--   Lattice Systems: la refl sub
-- statement:
--   The Lattice Systems construction uses the la refl sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1376-L1396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L1376-L1396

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

theorem Formalism.MainNotions.G.LatticeSystems.la_refl_sub {O Kf X : Type} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup X] [Module Kf X]
    [Module O X] [IsScalarTower O Kf X] {I : Type} [Finite I] (P : I → X) (hli : LinearIndependent Kf P)
    (Vs : Submodule Kf X) (hsp : Submodule.span Kf (Set.range P) = Vs)
    (A : Submodule O X) (hA : Submodule.span O (Set.range P) = A) :
    predual (dualLat O Kf (A.comap (Vs.subtype.restrictScalars O))) ≤
      A.comap (Vs.subtype.restrictScalars O) := by sorry
