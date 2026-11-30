-- Prove2me | Theorems.hex_d8.hex_1f.Thm_CrystallineSemistableComparison_Pb_pdPow_eq
-- name    : CrystallineSemistableComparison.Pb.pdPow_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:13:14.65058+00:00
-- url     : https://prove2.me/theorems/d81f26b2-d84e-55ad-88a9-96850aa0cf53
-- title:
--   Pb: pd Pow eq
-- statement:
--   The Pb construction uses the pd Pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/SEqOne.lean#L40-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/SEqOne.lean#L40-L40

import Mathlib
import Definitions.hex_c8.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HarishChandraFormulaStatement
import Definitions.hex_b9.hex_fd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DpZeroRight
import Definitions.hex_d4.hex_86.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {b : Base} (L : b.Fun)

theorem CrystallineSemistableComparison.Pb.pdPow_eq (T : Thick L) (r : ℕ) : T.pdPow r = pdP T.δ r := by sorry
