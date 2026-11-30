-- Prove2me | Theorems.hex_6e.hex_80.Thm_GlobalTheory_Ex_UnifModel_exists_split_point
-- name    : GlobalTheory.Ex.UnifModel.exists_split_point
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:10:30.763134+00:00
-- url     : https://prove2.me/theorems/6e80417c-22cd-5bd4-af49-a06fefb63488
-- title:
--   Unif Model: exists split point
-- statement:
--   The Unif Model construction uses the exists split point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ModuliModelUltrametricPoints.lean#L244-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ModuliModelUltrametricPoints.lean#L244-L285

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_9f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteTorusExtensionOfModel
import Definitions.hex_9e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtIsGtOfTorusExtension
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_89.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RangeSubsetAbLocusOfIsProper
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_94.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFinsetFactor
import Definitions.hex_d5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModuliModelUltrametricPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.UnifModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} (Y : Model Xo c β)

theorem GlobalTheory.Ex.UnifModel.exists_split_point (W : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [IsAdicComplete (IsLocalRing.maximalIdeal W) W] [CharZero W] (F : Type) [Field F] [IsAlgClosed F] [Algebra W F]
    [FaithfulSMul W F] [Algebra.IsAlgebraic W F] (y : Sp F ⟶ Xo.XF c) (b : O →+* W)
    (hy : y ≫ Y.j ≫ Y.s = spMap (algebraMap W F) ≫ spMap b) :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V) (f : W →+* V) (i : V →+* F)
      (χ : Sp V ⟶ Y.X) (t : SAB H (Sp V)) (_ : SABMap t Y.t χ), IsAdicComplete (IsLocalRing.maximalIdeal V) V ∧
      f.Finite ∧ Function.Injective i ∧ (∀ x, i (f x) = algebraMap W F x) ∧ spMap i ≫ χ = y ≫ Y.j ∧
      GlobalTheory.LN.PolAt t (jK V) ∧ GlobalTheory.LN.SplitOver t.G (IsLocalRing.maximalIdeal V) := by sorry
