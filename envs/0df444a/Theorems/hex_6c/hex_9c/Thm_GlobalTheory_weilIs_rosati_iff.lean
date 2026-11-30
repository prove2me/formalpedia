-- Prove2me | Theorems.hex_6c.hex_9c.Thm_GlobalTheory_weilIs_rosati_iff
-- name    : GlobalTheory.weilIs_rosati_iff
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T13:17:38.204097+00:00
-- url     : https://prove2.me/theorems/6c9cc303-5494-48a3-bd05-be8bb270b16a
-- title:
--   Global Theory: weil Is rosati iff
-- statement:
--   The Global Theory construction uses the weil Is rosati iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/WeilIsGrpPullbackIff.lean#L359-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/WeilIsGrpPullbackIff.lean#L359-L364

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

theorem GlobalTheory.weilIs_rosati_iff (hG : GlobalFnsSt) (hC : CubeSt) {S : Scheme.{0}} [IsLocallyNoetherian S] (P : PolAV S)
    (f g : P.A ⟶ P.A) [IsMonHom f] [IsMonHom g] (h : RosatiAdj P.A P.L f g) {T : Over S} (k : ℕ)
    (x y : T ⟶ P.A) (hx : x ^ k = 1) (hy : y ^ k = 1) (e : Γ(T.left, ⊤)ˣ) :
    WeilIs P.A P.L k (x ≫ f) y e ↔ WeilIs P.A P.L k x (y ≫ g) e := by sorry
