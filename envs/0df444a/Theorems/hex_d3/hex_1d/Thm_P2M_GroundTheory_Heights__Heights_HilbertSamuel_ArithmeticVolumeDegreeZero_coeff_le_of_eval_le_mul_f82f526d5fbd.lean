-- Prove2me | Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeDegreeZero_coeff_le_of_eval_le_mul_f82f526d5fbd
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeDegreeZero_coeff_le_of_eval_le_mul_f82f526d5fbd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:56:46.086887+00:00
-- url     : https://prove2.me/theorems/d31d6f16-4d4a-5044-b70e-e741fff06970
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Degree Zero coeff le of eval le mul f82f526d5fbd: P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Degree Zero
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Degree Zero coeff le of eval le mul f82f526d5fbd construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Degree Zero coeff le of eval le mul f82f526d5fbd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CoeffLeOfEvalLeMul.lean#L40-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/CoeffLeOfEvalLeMul.lean#L40-L75

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_04.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsSemipositiveRelTrivLine
import Definitions.hex_c1.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftIntersectionPolynomial
import Definitions.hex_a2.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftDegreePolynomial
import Definitions.hex_04.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftNefBig
import Definitions.hex_5c.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsShiftVolumeBound
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_96.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CoeffLeOfEvalLeMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ArithmeticVolumeDegreeZero

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeDegreeZero_coeff_le_of_eval_le_mul_f82f526d5fbd {D : ℕ} (p r : Polynomial ℝ) {C : ℝ} (hC : 0 ≤ C) (hp : p.natDegree ≤ D + 1)
    (hr : r.natDegree ≤ D) (hrD : r.coeff D ≤ 0)
    (h : ∀ q : ℕ, 1 ≤ q → p.eval (q : ℝ) ≤ C * ((q : ℝ) + 1) * r.eval (q : ℝ)) : p.coeff (D + 1) ≤ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ArithmeticVolumeDegreeZero».«coeff_le_of_eval_le_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeDegreeZero_coeff_le_of_eval_le_mul_f82f526d5fbd
