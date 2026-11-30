-- Prove2me | Theorems.hex_8c.hex_ee.Thm_ReciprocityTheory_AnForm_A_locallyIntegrable_comp_fst_real
-- name    : ReciprocityTheory.AnForm.A.locallyIntegrable_comp_fst_real
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T09:05:58.785416+00:00
-- url     : https://prove2.me/theorems/8ceee846-b647-471a-9050-ca39d3ce33de
-- title:
--   A: locally Integrable comp fst real
-- statement:
--   The A construction uses the locally Integrable comp fst real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PlurisubharmonicFunctions/LogInt.lean#L43-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PlurisubharmonicFunctions/LogInt.lean#L43-L57

import Definitions.hex_04.hex_e4.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LogIntSt
import Definitions.hex_b1.hex_c4.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LogInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A

theorem ReciprocityTheory.AnForm.A.locallyIntegrable_comp_fst_real {g : ℝ → ℝ} (hg : LocallyIntegrable g volume) :
    LocallyIntegrable (fun p : ℝ × ℝ => g p.1) volume := by sorry
