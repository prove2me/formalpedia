-- Prove2me | Theorems.hex_be.hex_e2.Thm_GlobalTheory_ModelData_Scalar_qEq_mul_right
-- name    : GlobalTheory.ModelData.Scalar.qEq_mul_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:31:41.901043+00:00
-- url     : https://prove2.me/theorems/bee2e814-a3a5-5a71-8fb6-311510a7c3e9
-- title:
--   Scalar: q Eq mul right
-- statement:
--   The Scalar construction uses the q Eq mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorsionLabelSystemsSeriesScalarIndependentOfLeve.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TorsionLabelSystemsSeriesScalarIndependentOfLeve.lean#L29-L32

import Mathlib
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
import Definitions.hex_59.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationSeriesTermsNestStatement
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantTermRepresentativeDependenceStatement
import Definitions.hex_ff.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionLabelSystemsSeriesScalarIndependentOfLeve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.ModelData
open GlobalTheory GlobalTheory.ModelData GlobalTheory.ModelData.Scalar

theorem GlobalTheory.ModelData.Scalar.qEq_mul_right {O : Type} [CommRing O] (N : NumD O) {k : ℕ} {p p' : N.QT k} (h : N.QEq p p') (r : N.QT k) :
    N.QEq (p * r) (p' * r) := by sorry
