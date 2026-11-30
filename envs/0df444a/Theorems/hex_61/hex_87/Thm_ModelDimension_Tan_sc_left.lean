-- Prove2me | Theorems.hex_61.hex_87.Thm_ModelDimension_Tan_sc_left
-- name    : ModelDimension.Tan.sc_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:29:04.742135+00:00
-- url     : https://prove2.me/theorems/6187bd72-cc4d-5b37-b9ff-de13379a83a0
-- title:
--   Tan: sc left
-- statement:
--   The Tan construction uses the sc left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsCorr.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/ExistsCorr.lean#L18-L19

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

theorem ModelDimension.Tan.sc_left {S : Scheme.{0}} (x : Spec (CommRingCat.of R) ⟶ S) (c : R) :
    (sc x c).left = Spec.map (CommRingCat.ofHom (epsMul c)) := by sorry
