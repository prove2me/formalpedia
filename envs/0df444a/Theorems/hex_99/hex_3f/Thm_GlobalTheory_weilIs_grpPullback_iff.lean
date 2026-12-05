-- Prove2me | Theorems.hex_99.hex_3f.Thm_GlobalTheory_weilIs_grpPullback_iff
-- name    : GlobalTheory.weilIs_grpPullback_iff
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T10:44:18.409422+00:00
-- url     : https://prove2.me/theorems/993ffb20-db32-4d76-95c0-4c2eb3071b80
-- title:
--   Global Theory: weil Is grp Pullback iff
-- statement:
--   The Global Theory construction uses the weil Is grp Pullback iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/WeilIsGrpPullbackIff.lean#L327-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/WeilIsGrpPullbackIff.lean#L327-L350

import Mathlib
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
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
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
open WeilCube

theorem GlobalTheory.weilIs_grpPullback_iff (hG : GlobalFnsSt) (hC : CubeSt) {S S' : Scheme.{0}} [IsLocallyNoetherian S]
    [IsLocallyNoetherian S'] (P : PolAV S) (P' : PolAV S') {f : S' ⟶ S} {φ : P'.A.left ⟶ P.A.left}
    (hp : IsGrpPullback P'.A P.A f φ) (w : LB.Iso P'.L (P.L.pull φ)) (hw : w.IsGen) {Z : Scheme.{0}} {t : Z ⟶ S}
    {t' : Z ⟶ S'} (ht : t = t' ≫ f) (k : ℕ) (x y : Over.mk t' ⟶ P'.A) (hx : x ^ k = 1) (hy : y ^ k = 1)
    (x₀ y₀ : Over.mk t ⟶ P.A) (ex : x₀.left = x.left ≫ φ) (ey : y₀.left = y.left ≫ φ) (e : Γ(Z, ⊤)ˣ) :
    WeilIs P.A P.L k x₀ y₀ e ↔ WeilIs P'.A P'.L k x y e := by sorry
