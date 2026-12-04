-- Prove2me | Theorems.hex_56.hex_66.Thm_GlobalTheory_RunJoin_InhAll_gap_prog
-- name    : GlobalTheory.RunJoin.InhAll.gap_prog
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:43:16.439761+00:00
-- url     : https://prove2.me/theorems/566671ed-bbd8-5609-9530-b86070f6a3cc
-- title:
--   Inh All: gap prog
-- statement:
--   The Inh All construction uses the gap prog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/N0LeNs.lean#L191-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/N0LeNs.lean#L191-L197

import Mathlib
import Definitions.hex_2d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PageOKRun
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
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

theorem GlobalTheory.RunJoin.InhAll.gap_prog (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) {p l : ℕ} (i : Fin p) (h : i.1 + 1 < p) :
    ((Tp D j X.T * (Tp D j X.T + 2 * D.R.r) : ℕ) : ℤ) ≤ gapZ (prog p l (X.Tq * X.Q - 2)) i + 2 := by sorry
