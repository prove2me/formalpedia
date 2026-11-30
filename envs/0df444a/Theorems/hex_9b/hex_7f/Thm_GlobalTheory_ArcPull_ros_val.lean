-- Prove2me | Theorems.hex_9b.hex_7f.Thm_GlobalTheory_ArcPull_ros_val
-- name    : GlobalTheory.ArcPull.ros_val
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:53:20.800439+00:00
-- url     : https://prove2.me/theorems/9b7fe2e6-5a1b-47fe-ad78-fdd964008fff
-- title:
--   Arc Pull: ros val
-- statement:
--   The Arc Pull construction uses the ros val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TraceFormTwistIsoOfPullback.lean#L55-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TraceFormTwistIsoOfPullback.lean#L55-L103

import Mathlib
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_65.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValEqOfAppInjective
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
variable {S S' : Scheme.{0}} {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A'] [IsCommMonObj A] [IsCommMonObj A']
  {f : S' ⟶ S} {Φ : A'.left ⟶ A.left} {L : LB A.left} {L' : LB A'.left}

theorem GlobalTheory.ArcPull.ros_val (hG : GlobalFnsSt) (gp : IsGrpPullback A' A f Φ) (hA' : IsAbelianScheme A') (hL : L.IsLB) (hL' : L'.IsLB)
    {w : LB.Iso L' (L.pull Φ)} (hw : w.IsGen) {a b : A ⟶ A} {a' b' : A' ⟶ A'} [IsMonHom a'] [IsMonHom b']
    (ha : a'.left ≫ Φ = Φ ≫ a.left) (hb : b'.left ≫ Φ = Φ ≫ b.left)
    {u : LB.Gen (LB.LinComb L (rosatiφ A a b) rosatiε)} {u' : LB.Gen (LB.LinComb L' (rosatiφ A' a' b') rosatiε)}
    (hu : TorusExt.IsRos L a b u) (hu' : TorusExt.IsRos L' a' b' u') {T' : Over S'} (x' y' : T' ⟶ A')
    (m : T'.left ⟶ (A ⊗ A).left) (hx : x'.left ≫ Φ = m ≫ (fst A A).left) (hy : y'.left ≫ Φ = m ≫ (snd A A).left)
    {z : T'.left} {J J'} (hJ : Good L z J) (hJ' : Good L' z J') :
    val u m z J = om w z J J' ((x' ≫ a') * y').left * (om w z J J' (x' ≫ a').left)⁻¹ * (om w z J J' y'.left)⁻¹ *
      (om w z J J' (x' * (y' ≫ b')).left)⁻¹ * om w z J J' x'.left * om w z J J' (y' ≫ b').left *
      val₂ u' z J' x' y' := by sorry
