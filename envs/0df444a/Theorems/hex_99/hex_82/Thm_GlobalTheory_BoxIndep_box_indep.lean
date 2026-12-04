-- Prove2me | Theorems.hex_99.hex_82.Thm_GlobalTheory_BoxIndep_box_indep
-- name    : GlobalTheory.BoxIndep.box_indep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:24:30.73638+00:00
-- url     : https://prove2.me/theorems/9982cff6-64af-5d69-b5cf-fa925b6c856e
-- title:
--   Box Indep: box indep
-- statement:
--   The Box Indep construction uses the box indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/BoxProductLinearIndependent.lean#L128-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/BoxProductLinearIndependent.lean#L128-L193

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_7a.hex_96.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_BoxProductLinearIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory
open GlobalTheory.BoxIndep
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {X Z : Scheme.{0}}

theorem GlobalTheory.BoxIndep.box_indep {S : Scheme.{0}} (j : ℕ) (A A' : PolAV S) (pA : IsPowPolAV A' A j) (F : Type) [Field F]
    (t : Spec (CommRingCat.of F) ⟶ S) (k m : ℕ)
    (b : Fin m → LB.Sec (LB.LinComb A.L (K := Fin 1) (fun _ => (snd (Over.mk t) A.A).left) (fun _ => (k : ℤ))))
    (hb : ∀ c : Fin m → F,
      (∀ jj, ∑ l, liftFun A.A _ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom (c l)) * (b l).f jj = 0) → c = 0)
    (t' : (Fin j → Fin m) →
      LB.Sec (LB.LinComb A'.L (K := Fin 1) (fun _ => (snd (Over.mk t) A'.A).left) (fun _ => (k : ℤ))))
    (ht : ∀ a, (∀ (Z : Scheme.{0}) (r : Z ⟶ ((Over.mk t) ⊗ A'.A).left) (z : Z) (J J'), Good A.L z J → Good A'.L z J' →
      (bw pA.w (r ≫ (snd (Over.mk t) A'.A).left) z (fun i => J ((r ≫ (snd (Over.mk t) A'.A).left) ≫ (pA.pr i).left))
        (J' (r ≫ (snd (Over.mk t) A'.A).left)) ^ k).val * sval (t' a) r z J' =
        ∏ i, sval (b (a i)) (r ≫ ((Over.mk t) ◁ pA.pr i).left) z J))
    (c : (Fin j → Fin m) → F)
    (hc : ∀ jj, ∑ a, liftFun A'.A _ ((Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom (c a)) * (t' a).f jj = 0) :
    c = 0 := by sorry
