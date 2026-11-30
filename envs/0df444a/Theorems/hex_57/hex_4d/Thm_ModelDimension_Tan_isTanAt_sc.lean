-- Prove2me | Theorems.hex_57.hex_4d.Thm_ModelDimension_Tan_isTanAt_sc
-- name    : ModelDimension.Tan.isTanAt_sc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:28:12.196144+00:00
-- url     : https://prove2.me/theorems/574ddba6-3929-4169-a506-cbca391b36b9
-- title:
--   Tan: is Tan At sc
-- statement:
--   The Tan construction uses the is Tan At sc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsCorr.lean#L126-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsCorr.lean#L126-L130

import Mathlib
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b8.hex_ff.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsCorr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Tan
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (IsGrpPullback pushHom preHom)
variable {R : Type} [CommRing R]
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {F : Type} [CommRing F]

theorem ModelDimension.Tan.isTanAt_sc {z : Spec (CommRingCat.of R) ⟶ X} {v : epsAt z ⟶ G} (hv : IsTanAt G z v) (c : R) :
    IsTanAt G z (sc z c ≫ v) := by sorry
