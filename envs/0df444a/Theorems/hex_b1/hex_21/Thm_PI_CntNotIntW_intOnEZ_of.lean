-- Prove2me | Theorems.hex_b1.hex_21.Thm_PI_CntNotIntW_intOnEZ_of
-- name    : PI.CntNotIntW.intOnEZ_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:42:25.197662+00:00
-- url     : https://prove2.me/theorems/b121ebd0-a260-506a-b35e-21580fe6b946
-- title:
--   Cnt Not Int W: int On EZ of
-- statement:
--   The Cnt Not Int W construction uses the int On EZ of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/Development.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/Development.lean#L30-L36

import Mathlib
import Definitions.hex_b8.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_Reduce
import Definitions.hex_75.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotIntW
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.CntNotIntW.intOnEZ_of (hL : IntL) (hG : IntG) : IntOnEZ := by sorry
