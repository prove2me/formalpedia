-- Prove2me | Theorems.hex_8f.hex_b3.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rowClass_of_split
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.rowClass_of_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:54:36.103445+00:00
-- url     : https://prove2.me/theorems/8fb36c8b-0882-51a1-ba9a-d0a18979a695
-- title:
--   Rows Mass W: row Class of split
-- statement:
--   The Rows Mass W construction uses the row Class of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L498-L498
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L498-L498

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabFSymmMemPerp
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.rowClass_of_split (hS : RowSplitF) : RowClass := by sorry
