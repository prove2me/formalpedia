-- Prove2me | Theorems.hex_71.hex_58.Thm_GlobalTheory_JetIntegral_topCoeff_epsMap
-- name    : GlobalTheory.JetIntegral.topCoeff_epsMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T19:13:57.741694+00:00
-- url     : https://prove2.me/theorems/715893e0-49cf-578c-9216-137617fe5535
-- title:
--   Jet Integral: top Coeff eps Map
-- statement:
--   The Jet Integral construction uses the top Coeff eps Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidModelSectionJetEvaluation.lean#L117-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidModelSectionJetEvaluation.lean#L117-L120

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_35.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidModelSectionJetEvaluation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
open GlobalTheory GlobalTheory.JetIntegral
open MvPolynomial
variable {R R' : Type} [CommRing R] [CommRing R']

theorem GlobalTheory.JetIntegral.topCoeff_epsMap (f : R →+* R') {k : ℕ} (z : EpsAlg R k) :
    topCoeff R' k (epsMap f k z) = f (topCoeff R k z) := by sorry
