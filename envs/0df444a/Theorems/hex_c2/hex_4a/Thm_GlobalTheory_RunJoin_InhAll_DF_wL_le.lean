-- Prove2me | Theorems.hex_c2.hex_4a.Thm_GlobalTheory_RunJoin_InhAll_DF_wL_le
-- name    : GlobalTheory.RunJoin.InhAll.DF_wL_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:53:34.973518+00:00
-- url     : https://prove2.me/theorems/c24a8e11-958f-5578-880b-a8ef9d57bf5e
-- title:
--   Inh All: DF w L le
-- statement:
--   The Inh All construction uses the DF w L le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/N0LeNs.lean#L223-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/N0LeNs.lean#L223-L224

import Mathlib
import Definitions.hex_2d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PageOKRun
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
import Theorems.hex_67.hex_e2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_DF_wL_le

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

theorem GlobalTheory.RunJoin.InhAll.DF_wL_le (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) :
    (DF (wL j X) : ℝ) ≤ (D.R.f : ℝ) * D.R.r * ((X.Q0 : ℝ) + D.R.r * X.Q) := by sorry
