-- Prove2me | Theorems.hex_7f.hex_4f.Thm_ReciprocityTheory_AnForm_A_PshLap_complexLine_apply
-- name    : ReciprocityTheory.AnForm.A.PshLap.complexLine_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T09:05:16.225428+00:00
-- url     : https://prove2.me/theorems/7f4fac5f-f07b-445e-a997-6b9a9cf01097
-- title:
--   Psh Lap: complex Line apply
-- statement:
--   The Psh Lap construction uses the complex Line apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PlurisubharmonicFunctions/PshBasic.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PlurisubharmonicFunctions/PshBasic.lean#L24-L24

import Definitions.hex_06.hex_be.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshLap
import Definitions.hex_e5.hex_fd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMean
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Set Filter Topology Real
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.A.PshLap
noncomputable section
variable {D : ℕ}

theorem ReciprocityTheory.AnForm.A.PshLap.complexLine_apply (w : Fin D → ℂ) (a : ℂ) : L0 w a = a • w := by sorry
