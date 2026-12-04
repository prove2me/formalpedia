-- Prove2me | Theorems.hex_4e.hex_c4.Thm_GlobalTheory_TorsionLift_finiteRing_sq_sub_mul_sq_eq_of_card
-- name    : GlobalTheory.TorsionLift.finiteRing_sq_sub_mul_sq_eq_of_card
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:57:19.071261+00:00
-- url     : https://prove2.me/theorems/4ec45f06-741e-5f8a-9819-adb5909172ec
-- title:
--   Torsion Lift: finite Ring sq sub mul sq eq of card
-- statement:
--   The Torsion Lift construction uses the finite Ring sq sub mul sq eq of card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/TorsionLiftAbelianPartFiniteExtension.lean#L164-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/TorsionLiftAbelianPartFiniteExtension.lean#L164-L216

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_7c.hex_01.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionGeometricPointOfField
import Definitions.hex_cc.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_OverPointsExtOfInjective
import Definitions.hex_42.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFinsetPointExtendsValuationSubalgebra
import Definitions.hex_0d.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianPartImageEqOneIffTorusPoint
import Definitions.hex_b1.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianPartImageOneMulInv
import Definitions.hex_51.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsLiftExtending
import Definitions.hex_9d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFormalTorusPointsSemiAbelianModel
import Definitions.hex_c3.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionLiftAbelianPartFiniteExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.TorsionLift
variable {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] {A : PolAV (Spec (CommRingCat.of (FractionRing V)))}
  {G : Over (Spec (CommRingCat.of V))} [GrpObj G] [IsCommMonObj G] {s : HidaSetting V A G}

theorem GlobalTheory.TorsionLift.finiteRing_sq_sub_mul_sq_eq_of_card (t : Tower s) (a : t.Alg) (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing V) F]
    [Algebra.IsAlgebraic (FractionRing V) F] [Algebra V F] [IsScalarTower V (FractionRing V) F] (N : ℕ) (hN : 1 ≤ N)
    (hfin : Finite {x : TF (R := V) F ⟶ a.B // x ^ N = 1}) :
    ∃ (W : Subalgebra V F) (_ : IsLocalRing W),
      IsAdicComplete ((IsLocalRing.maximalIdeal V).map (algebraMap V W)) W ∧ IsLocalHom (algebraMap V W) ∧
      (∀ z : F, z ^ N = 1 → z ∈ W) ∧ ∀ x : TF (R := V) F ⟶ a.B, x ^ N = 1 →
        ∃ (y : PT V W ⟶ G) (b : PT V W ⟶ a.B), y ^ N = 1 ∧ Im t a W y b ∧
          Spec.map (CommRingCat.ofHom W.val.toRingHom) ≫ b.left = x.left := by sorry
