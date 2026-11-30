-- Prove2me | Theorems.hex_da.hex_8e.Thm_ReciprocityTheory_AnForm_M_pushForward
-- name    : ReciprocityTheory.AnForm.M.pushForward
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T05:51:49.547892+00:00
-- url     : https://prove2.me/theorems/da8e88b2-2627-5b2f-a919-666b419ec21d
-- title:
--   M: push Forward
-- statement:
--   The M construction uses the push Forward property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PotentialTheory/PushLocalStatement.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/PotentialTheory/PushLocalStatement.lean#L23-L23

import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_5f.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PushAFinsumInter
import Definitions.hex_a4.hex_90.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PushBForward
import Definitions.hex_64.hex_a8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PushLocalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open MeasureTheory FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section

theorem ReciprocityTheory.AnForm.M.pushForward : PushForwardStatement := by sorry
