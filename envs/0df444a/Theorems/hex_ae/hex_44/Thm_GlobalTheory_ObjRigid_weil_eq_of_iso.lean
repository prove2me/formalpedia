-- Prove2me | Theorems.hex_ae.hex_44.Thm_GlobalTheory_ObjRigid_weil_eq_of_iso
-- name    : GlobalTheory.ObjRigid.weil_eq_of_iso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:17:04.281625+00:00
-- url     : https://prove2.me/theorems/ae446cfe-71dd-4fee-9ce9-51d6b734126b
-- title:
--   Obj Rigid: weil eq of iso
-- statement:
--   The Obj Rigid construction uses the weil eq of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ObjMapUniqueOfIsDominant.lean#L26-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ObjMapUniqueOfIsDominant.lean#L26-L48

import Mathlib
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_9f.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabMapCubical
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Definitions.hex_a6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqOfDominantGeometricPointsOfUnramified
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_84.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ObjMapUniqueOfIsDominant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
open GlobalTheory.ObjRigid

theorem GlobalTheory.ObjRigid.weil_eq_of_iso {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : LB A.left} (hL : L.IsLB)
    (θ : A ≅ A) [IsMonHom θ.hom] (w : LB.Iso L (L.pull θ.hom.left)) (hw : w.IsGen) {T : Over S}
    [Subsingleton T.left] (k : ℤ) (x y : T ⟶ A) (c c₀ : Γ(T.left, ⊤)ˣ) (h : Out.WeilIs A L k x y c)
    (h₀ : Out.WeilIs A L k (x ≫ θ.hom) (y ≫ θ.hom) c₀) : c = c₀ := by sorry
