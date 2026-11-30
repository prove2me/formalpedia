-- Prove2me | Theorems.hex_9a.hex_22.Thm_GlobalTheory_T_log_singular_integrable_disc
-- name    : GlobalTheory.T.log_singular_integrable_disc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:31:26.426016+00:00
-- url     : https://prove2.me/theorems/9a2231dd-4f30-4163-8dfe-bd9aaf9c4507
-- title:
--   T: log singular integrable disc
-- statement:
--   The T construction uses the log singular integrable disc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogSingularIntegrableDiscStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogSingularIntegrableDiscStatement.lean#L8-L9

import Mathlib
import Definitions.hex_8f.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogSingularIntegrableDisc
import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogSingularIntegrableDiscStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.log_singular_integrable_disc : ∀ r : ℝ, r ≤ 1 / 2 → ∫⁻ u in Metric.ball (0 : ℂ) r, ENNReal.ofReal (1 / (‖u‖ ^ 2 * tOf u ^ 2)) < ⊤ := by sorry
