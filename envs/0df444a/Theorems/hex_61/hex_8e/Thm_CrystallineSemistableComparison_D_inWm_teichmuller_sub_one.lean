-- Prove2me | Theorems.hex_61.hex_8e.Thm_CrystallineSemistableComparison_D_inWm_teichmuller_sub_one
-- name    : CrystallineSemistableComparison.D.inWm_teichmuller_sub_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:30:18.87127+00:00
-- url     : https://prove2.me/theorems/618ecfd6-61b9-56f1-b361-4d2733226d1f
-- title:
--   D: in Wm teichmuller sub one
-- statement:
--   The D construction uses the in Wm teichmuller sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/InWmTeichmullerSubOne.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/InWmTeichmullerSubOne.lean#L42-L48

import Mathlib
import Definitions.hex_f6.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesAcrZero
import Definitions.hex_1e.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ForD
import Definitions.hex_8f.hex_7e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_InWmTeichmullerSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.D
variable (l : ℕ) [Fact l.Prime]

theorem CrystallineSemistableComparison.D.inWm_teichmuller_sub_one (h : ObFacts l) (x : Ob l) (hx : ¬ IsUnit (x - 1)) :
    InWm l (WittVector.teichmuller l x - 1) := by sorry
