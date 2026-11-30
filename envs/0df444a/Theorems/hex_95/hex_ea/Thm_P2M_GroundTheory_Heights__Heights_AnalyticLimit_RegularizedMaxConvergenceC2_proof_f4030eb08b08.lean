-- Prove2me | Theorems.hex_95.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegularizedMaxConvergenceC2_proof_f4030eb08b08
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegularizedMaxConvergenceC2_proof_f4030eb08b08
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T13:32:15.135478+00:00
-- url     : https://prove2.me/theorems/95ea70de-4e3f-43b7-b2dc-0a1f7c53c181
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Regularized Max Convergence C2 proof f4030eb08b08: P2 M Ground Theory Heights  Heights Analytic Limit Regularized Max Convergence C2 proof f4030eb08b
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Regularized Max Convergence C2 proof f4030eb08b08 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Regularized Max Convergence C2 proof f4030eb08b08 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/RegularizedMaxC2ExampleRealLine.lean#L270-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/RegularizedMaxC2ExampleRealLine.lean#L270-L322

import Mathlib
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_c4.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_RegularizedMaxC2ExampleRealLine
import Theorems.hex_8b.hex_94.Thm_ReciprocityTheory_AnForm_A_abs_regMax_le
import Theorems.hex_a6.hex_a7.Thm_ReciprocityTheory_AnForm_A_fderiv2_regMax
import Theorems.hex_90.hex_0b.Thm_ReciprocityTheory_AnForm_A_regMax_add_const
import Theorems.hex_8b.hex_8d.Thm_ReciprocityTheory_AnForm_A_regMax_comp_fderiv2
import Theorems.hex_f2.hex_d4.Thm_ReciprocityTheory_AnForm_A_regMax_contDiff
import Theorems.hex_5b.hex_77.Thm_ReciprocityTheory_AnForm_A_regMax_fderiv_nonneg
import Theorems.hex_e7.hex_c1.Thm_ReciprocityTheory_AnForm_A_regMax_fderiv_sum
import Theorems.hex_49.hex_7b.Thm_ReciprocityTheory_AnForm_A_regMax_one_fderiv2_bound
import Theorems.hex_d0.hex_6b.Thm_ReciprocityTheory_AnForm_A_two_le_inf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology Metric
open ReciprocityTheory.AnForm.A (regMax regMax_contDiff regMax_add_const abs_regMax_le regMax_fderiv_sum
  regMax_fderiv_nonneg fderiv2_regMax regMax_one_fderiv2_bound regMax_comp_fderiv2 two_le_inf)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegularizedMaxConvergenceC2_proof_f4030eb08b08 : RegularizedMaxConvergenceC2.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«RegularizedMaxConvergenceC2».«proof» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegularizedMaxConvergenceC2_proof_f4030eb08b08
