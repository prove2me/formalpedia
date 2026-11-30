-- Prove2me | Theorems.hex_cf.hex_61.Thm_PI_SzCt_W_N_le_N
-- name    : PI.SzCt.W.N_le_N
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:49:05.153519+00:00
-- url     : https://prove2.me/theorems/cf614387-2821-5582-8077-8d9ab651a5ae
-- title:
--   W: N le N
-- statement:
--   The W construction uses the N le N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeCount/BlockRowLe.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeCount/BlockRowLe.lean#L10-L13

import Definitions.hex_01.hex_89.Def_Formalism_PeriodIntegrals_SzCt
import Definitions.hex_cc.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_BlockRowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.G
open scoped BigOperators
open PI PI.SzCt PI.SzCt.W

theorem PI.SzCt.W.N_le_N (D : D7) (j : ℕ) : D.R.N (j - 1) ≤ D.R.N j := by sorry
