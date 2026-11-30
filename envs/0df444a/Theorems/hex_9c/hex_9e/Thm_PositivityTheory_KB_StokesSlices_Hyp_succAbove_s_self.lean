-- Prove2me | Theorems.hex_9c.hex_9e.Thm_PositivityTheory_KB_StokesSlices_Hyp_succAbove_s_self
-- name    : PositivityTheory.KB.StokesSlices.Hyp.succAbove_s_self
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:59:55.803448+00:00
-- url     : https://prove2.me/theorems/9c9ea5fe-74a8-4e22-bcc0-a01d1cd37670
-- title:
--   Hyp: succ Above s self
-- statement:
--   The Hyp construction uses the succ Above s self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/StokesSimplices/InsertNthSuccEq.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/StokesSimplices/InsertNthSuccEq.lean#L32-L35

import Definitions.hex_c7.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SubSlice
import Definitions.hex_7a.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_InsertNthSuccEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Function MeasureTheory
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StokesSlices
open PositivityTheory.KB.StokesSlices.Hyp
variable {n : ℕ}

theorem PositivityTheory.KB.StokesSlices.Hyp.succAbove_s_self (i : Fin (n + 1)) : i.succ.succAbove i = i.castSucc := by sorry
