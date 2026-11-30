-- Prove2me | Theorems.hex_c4.hex_68.Thm_P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_mem_isolatedFibrePts_7ed4bf8818a1
-- name    : P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_mem_isolatedFibrePts_7ed4bf8818a1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:38:32.070265+00:00
-- url     : https://prove2.me/theorems/c468a04f-8638-52ed-940e-8b3d41f4f679
-- title:
--   P2 M Ground Theory Heights  Heights Tube Deep Area Count mem isolated Fibre Pts 7ed4bf8818a1: P2 M Ground Theory Heights  Heights Tube Deep Area Count mem isolated Fibre Pts 7ed4bf8818a1
-- statement:
--   The P2 M Ground Theory Heights  Heights Tube Deep Area Count mem isolated Fibre Pts 7ed4bf8818a1 construction uses the P2 M Ground Theory Heights  Heights Tube Deep Area Count mem isolated Fibre Pts 7ed4bf8818a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PTubeDeepAreaCount.lean#L81-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PTubeDeepAreaCount.lean#L81-L120

import Mathlib
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_74.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StTubeDeepAreaCount
import Definitions.hex_de.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StIsolatedPointsCount
import Definitions.hex_51.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetAreaCompare
import Definitions.hex_2a.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaMultiplicityWeight
import Definitions.hex_68.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PTubeDeepAreaCount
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.TubeDeepAreaCount
variable {n d : ℕ}

theorem P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_mem_isolatedFibrePts_7ed4bf8818a1 {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin (d + 1)) (Fin n) ℂ}
    (P : MvPolynomial (Fin (d + 1)) ℂ) (I : Fin d → Fin n) {x : Fin n → ℂ}
    {s : (Fin (d + 1) → ℂ) → Fin n → ℂ} (hsh : IsSheetAt J A x s)
    (hdet : deepJacDet P s I (A *ᵥ x) ≠ 0) :
    x ∈ isolatedFibrePts J (phiPoly A P I) (deepMap P s I (A *ᵥ x)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TubeDeepAreaCount».«mem_isolatedFibrePts» := P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_mem_isolatedFibrePts_7ed4bf8818a1
