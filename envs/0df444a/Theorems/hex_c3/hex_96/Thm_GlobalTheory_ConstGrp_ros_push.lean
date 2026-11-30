-- Prove2me | Theorems.hex_c3.hex_96.Thm_GlobalTheory_ConstGrp_ros_push
-- name    : GlobalTheory.ConstGrp.ros_push
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:21:16.602981+00:00
-- url     : https://prove2.me/theorems/c3963798-fd03-4c8a-aace-017e99774a12
-- title:
--   Const Grp: ros push
-- statement:
--   The Const Grp construction uses the ros push property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PmapsOfGenRelR.lean#L108-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PmapsOfGenRelR.lean#L108-L161

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubicalSymmetryTransport
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.ConstGrp
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
  {f : S' ⟶ S} {F : G'.left ⟶ G.left} (gp : IsGrpPullback G' G f F)

theorem GlobalTheory.ConstGrp.ros_push (hG : GlobalFnsSt) (hA : IsAbelianScheme G') {L : LB G.left} {L' : LB G'.left} (hL : L.IsLB)
    (hL' : L'.IsLB) {w : LB.Iso L' (L.pull F)} (hw : PGen w) {a b : G ⟶ G} {a' b' : G' ⟶ G'} [IsMonHom a'] [IsMonHom b']
    (ha : a'.left ≫ F = F ≫ a.left) (hb : b'.left ≫ F = F ≫ b.left)
    (u : LB.Gen (LB.LinComb L (rosatiφ G a b) rosatiε)) (hu : u.IsGen)
    (u₀ : LB.Gen.Corr L _ _ _ _ (LB.pullGen L _ _ u (zero2 G)) (LB.oneGen L))
    (u' : LB.Gen (LB.LinComb L' (rosatiφ G' a' b') rosatiε)) (hu' : u'.IsGen)
    (u₀' : LB.Gen.Corr L' _ _ _ _ (LB.pullGen L' _ _ u' (zero2 G')) (LB.oneGen L'))
    {T : Over S'} (x y : T ⟶ G') {z : T.left}
    {J J'} (hJ : Good L z J) (hJ' : Good L' z J') (h : (T.left ⟶ G'.left) → (T.left.presheaf.stalk z)ˣ)
    (hh : ∀ q, h q = gw w q z (J (q ≫ F)) (J' q)) :
    val₂ u (T := Over.mk (T.hom ≫ f)) z J (pushHom gp T x) (pushHom gp T y) =
      (h ((x ≫ a') * y).left * (h (x ≫ a').left)⁻¹ * (h y.left)⁻¹ * (h (x * (y ≫ b')).left)⁻¹ * h x.left *
        h (y ≫ b').left) * val₂ u' z J' x y := by sorry
