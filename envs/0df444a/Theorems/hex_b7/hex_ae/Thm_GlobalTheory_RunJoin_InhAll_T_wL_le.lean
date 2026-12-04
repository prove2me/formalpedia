-- Prove2me | Theorems.hex_b7.hex_ae.Thm_GlobalTheory_RunJoin_InhAll_T_wL_le
-- name    : GlobalTheory.RunJoin.InhAll.T_wL_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:36:14.081722+00:00
-- url     : https://prove2.me/theorems/b7ae9aaa-2991-5677-8580-1f15f8999666
-- title:
--   Inh All: T w L le
-- statement:
--   The Inh All construction uses the T w L le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/N0LeNs.lean#L226-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/N0LeNs.lean#L226-L263

import Mathlib
import Definitions.hex_2d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PageOKRun
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
import Theorems.hex_c9.hex_8f.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_T_wL_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunJoin GlobalTheory.RunJoin.InhAll
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Num GlobalTheory.RunJoin GlobalTheory.RunJoin.Inh
open GlobalTheory.Survey.NumericBoundConstants
variable {D : D7} {j : ℕ}
variable (X : RunN D) (j)
variable {j}

theorem GlobalTheory.RunJoin.InhAll.T_wL_le : (X.T : ℝ) * (wL j X).size ≤ (ka j X).size + X.T := by sorry
