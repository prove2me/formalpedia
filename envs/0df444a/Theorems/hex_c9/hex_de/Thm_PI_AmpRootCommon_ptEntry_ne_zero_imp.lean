-- Prove2me | Theorems.hex_c9.hex_de.Thm_PI_AmpRootCommon_ptEntry_ne_zero_imp
-- name    : PI.AmpRootCommon.ptEntry_ne_zero_imp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:40:00.86315+00:00
-- url     : https://prove2.me/theorems/c9defbd2-cbc9-5633-81c4-11f1464a4006
-- title:
--   Amp Root Common: pt Entry ne zero imp
-- statement:
--   The Amp Root Common construction uses the pt Entry ne zero imp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupBasics/PtEntryNeZeroImp.lean#L13-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RootSubgroupBasics/PtEntryNeZeroImp.lean#L13-L28

import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_a3.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_PtEntryNeZeroImp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AmpRootCommon
open Formalism.MainNotions.S

theorem PI.AmpRootCommon.ptEntry_ne_zero_imp : ∀ (bs : List (ℂ × ℕ)) (i j : ℕ), ptEntry bs i j ≠ 0 → j = pv bs i
  := by sorry
