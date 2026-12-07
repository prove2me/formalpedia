-- Prove2me | Theorems.hex_63.hex_e6.Thm_P2M_GroundTheory_Global_Quadratic_classNumber_mul_regulator_eq_of_discr_pos__33d4f3850b33
-- name    : P2M_GroundTheory_Global_Quadratic_classNumber_mul_regulator_eq_of_discr_pos__33d4f3850b33
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:05:39.430057+00:00
-- url     : https://prove2.me/theorems/63e65bbf-4a60-5dce-bbf7-ef1ae9745fec
-- title:
--   P2 M Ground Theory Global Quadratic class Number mul regulator eq of discr pos  33d4f3850b33: P2 M Ground Theory Global Quadratic class Number mul regulator eq of discr pos  33d4f3850b33
-- statement:
--   The P2 M Ground Theory Global Quadratic class Number mul regulator eq of discr pos  33d4f3850b33 construction uses the P2 M Ground Theory Global Quadratic class Number mul regulator eq of discr pos  33d4f3850b33 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticConductor.lean#L173-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/AnalyticClassNumber/QuadraticConductor.lean#L173-L176

import Mathlib
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
import Definitions.hex_f6.hex_1f.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticHurwitzZero
import Definitions.hex_6b.hex_f9.Def_GroundTheory_GlobalFields_Artin_ConductorInduction
import Definitions.hex_ea.hex_02.Def_GroundTheory_GlobalFields_Artin_ConductorOneDim
import Definitions.hex_90.hex_b4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticConductor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Module GroundTheory.LocalField NumberField.InfinitePlace NumberField.Units
open scoped Real
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

theorem P2M_GroundTheory_Global_Quadratic_classNumber_mul_regulator_eq_of_discr_pos__33d4f3850b33 (hd : 0 < discr K) :
    ((classNumber K * regulator K : ℝ) : ℂ) = Real.sqrt (discr K : ℝ) *
      DirichletCharacter.LFunction (kroneckerChar K) 1 / 2 := by sorry

alias «GroundTheory».«Global».«Quadratic».«classNumber_mul_regulator_eq_of_discr_pos'» := P2M_GroundTheory_Global_Quadratic_classNumber_mul_regulator_eq_of_discr_pos__33d4f3850b33
