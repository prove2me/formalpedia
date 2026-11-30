-- Prove2me | Theorems.hex_85.hex_00.Thm_GlobalTheory_ArcPull_exists_oAct
-- name    : GlobalTheory.ArcPull.exists_oAct
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:37:31.753032+00:00
-- url     : https://prove2.me/theorems/85009929-07ef-469e-bb72-ba852fa8a2e9
-- title:
--   Arc Pull: exists o Act
-- statement:
--   The Arc Pull construction uses the exists o Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TraceFormTwistIsoOfPullback.lean#L174-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TraceFormTwistIsoOfPullback.lean#L174-L212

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
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'}
variable {D : DegPre R} {D' : DegPre R'} (hD : IsPullDeg φ D D')
variable {O : Type} [CommRing O] [StarRing O] [Module O D.X] [Module O D'.X]

theorem GlobalTheory.ArcPull.exists_oAct (hG : GlobalFnsSt) (hφ : Function.Injective φ) (oa : D.OAct O)
    (hx : ∀ (a : O) y, hD.xe (a • y) = a • hD.xe y) :
    ∃ oa' : D'.OAct O, ∀ a, (oa'.onB.act a).left ≫ proj hD = proj hD ≫ (oa.onB.act a).left := by sorry
