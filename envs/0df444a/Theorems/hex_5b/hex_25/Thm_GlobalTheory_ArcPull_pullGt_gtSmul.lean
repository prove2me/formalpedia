-- Prove2me | Theorems.hex_5b.hex_25.Thm_GlobalTheory_ArcPull_pullGt_gtSmul
-- name    : GlobalTheory.ArcPull.pullGt_gtSmul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:01:24.682814+00:00
-- url     : https://prove2.me/theorems/5b257e2d-6cef-434e-ac26-ae01d9ced5f0
-- title:
--   Arc Pull: pull Gt gt Smul
-- statement:
--   The Arc Pull construction uses the pull Gt gt Smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PullQkSurjective.lean#L151-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/PullQkSurjective.lean#L151-L183

import Mathlib
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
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
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg φ D D') {F : Type} [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]
variable (hG : GlobalFnsSt) (hF : Compat φ F)
variable {O : Type} [CommRing O] [StarRing O] [Module O D.X] [Module O D'.X] {oa : D.OAct O} {oa' : D'.OAct O}
  (hx : ∀ (a : O) y, hD.xe (a • y) = a • hD.xe y)
  (ho : ∀ a, (oa'.onB.act a).left ≫ proj hD = proj hD ≫ (oa.onB.act a).left)
include hx ho

theorem GlobalTheory.ArcPull.pullGt_gtSmul (a : O) (g : GtPtF D F) :
    pullGt hD hG hF (gtSmul hG oa a g) = gtSmul hG oa' a (pullGt hD hG hF g) := by sorry
