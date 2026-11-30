-- Prove2me | Theorems.hex_85.hex_10.Thm_PI_EF_logTerm_nonneg
-- name    : PI.EF.logTerm_nonneg
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:25:26.396923+00:00
-- url     : https://prove2.me/theorems/851094f4-b5b4-4468-89c6-c3eed70fda94
-- title:
--   EF: log Term nonneg
-- statement:
--   The EF construction uses the log Term nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ExplicitFormula/PerronSum.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ExplicitFormula/PerronSum.lean#L40-L41

import Mathlib
import Definitions.hex_54.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_GoodHeightExists
import Definitions.hex_00.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_PerronSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.EF
open Finset

theorem PI.EF.logTerm_nonneg (c : ℝ) (n : ℕ) : 0 ≤ logTerm c n := by sorry
