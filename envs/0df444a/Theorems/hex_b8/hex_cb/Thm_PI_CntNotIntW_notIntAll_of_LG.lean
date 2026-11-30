-- Prove2me | Theorems.hex_b8.hex_cb.Thm_PI_CntNotIntW_notIntAll_of_LG
-- name    : PI.CntNotIntW.notIntAll_of_LG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:42:26.780158+00:00
-- url     : https://prove2.me/theorems/b8cb655e-75a7-5610-8b51-db60d3a50981
-- title:
--   Cnt Not Int W: not Int All of LG
-- statement:
--   The Cnt Not Int W construction uses the not Int All of LG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/Development.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/Development.lean#L38-L39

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

theorem PI.CntNotIntW.notIntAll_of_LG (hL : IntL) (hG : IntG) : PI.CntLocalParts.NotIntAll := by sorry
