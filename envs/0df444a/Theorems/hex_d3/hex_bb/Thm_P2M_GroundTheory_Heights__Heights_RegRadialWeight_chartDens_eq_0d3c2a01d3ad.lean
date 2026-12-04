-- Prove2me | Theorems.hex_d3.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_RegRadialWeight_chartDens_eq_0d3c2a01d3ad
-- name    : P2M_GroundTheory_Heights__Heights_RegRadialWeight_chartDens_eq_0d3c2a01d3ad
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T04:17:22.194854+00:00
-- url     : https://prove2.me/theorems/d3bb1ffb-bdd0-44f6-83a8-a3ea1191c373
-- title:
--   P2 M Ground Theory Heights  Heights Reg Radial Weight chart Dens eq 0d3c2a01d3ad: P2 M Ground Theory Heights  Heights Reg Radial Weight chart Dens eq 0d3c2a01d3ad
-- statement:
--   The P2 M Ground Theory Heights  Heights Reg Radial Weight chart Dens eq 0d3c2a01d3ad construction uses the P2 M Ground Theory Heights  Heights Reg Radial Weight chart Dens eq 0d3c2a01d3ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PRegRadialWeight.lean#L183-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PRegRadialWeight.lean#L183-L208

import Mathlib
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_4d.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StRegRadialWeight
import Definitions.hex_47.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StStokesOnChart
import Definitions.hex_85.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompact
import Definitions.hex_42.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StRadialPrimitive
import Definitions.hex_a4.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StMaDensLogPow
import Definitions.hex_d2.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMaDensChain
import Definitions.hex_1b.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PChartMassCompact
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_98.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFiniteProjectionCluster
import Definitions.hex_19.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffBoundaryBound
import Definitions.hex_3e.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PRegRadialWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.RegRadialWeight
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_RegRadialWeight_chartDens_eq_0d3c2a01d3ad (hLP : MaDensLogPow.Statement) {e : ℕ} (J : Ideal (MvPolynomial (Fin n) ℂ))
    (A : Matrix (Fin (e + 1 + 1)) (Fin n) ℂ) (hA : IsFiniteProjection J A) (x : Fin n → ℂ)
    (G : (Fin n → ℂ) → ℝ) (Q a b : ℝ → ℝ)
    (hQ : ContDiff ℝ 2 Q) (hQ0 : deriv Q 0 = a 0) (hQ0' : deriv (deriv Q) 0 = 0) (hb0 : b 0 = 0)
    (hQt : ∀ t, 0 < t → deriv Q t * t ^ (e + 1) = a t * t ^ (e + 1) - b t ∧
      deriv (deriv Q) t * t ^ (e + 2) = ((e + 1 : ℕ) : ℝ) * b t) (y : Fin (e + 1 + 1) → ℂ) :
    chartDens J A (fun z => b (euclPot (z - x))) (vecCons G fun _ : Fin (e + 1) => logDistSq x) y =
      chartDens J A (fun z => a (euclPot (z - x))) (vecCons G fun _ : Fin (e + 1) => euclPot) y -
        chartDens J A (fun _ => 1) (vecCons (fun z => Q (euclPot (z - x))) (vecCons G fun _ : Fin e => euclPot)) y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«RegRadialWeight».«chartDens_eq» := P2M_GroundTheory_Heights__Heights_RegRadialWeight_chartDens_eq_0d3c2a01d3ad
