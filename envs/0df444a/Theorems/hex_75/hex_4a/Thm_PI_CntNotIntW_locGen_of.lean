-- Prove2me | Theorems.hex_75.hex_4a.Thm_PI_CntNotIntW_locGen_of
-- name    : PI.CntNotIntW.locGen_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:43:01.653484+00:00
-- url     : https://prove2.me/theorems/754a1265-75aa-51f8-9706-0205dab4c70d
-- title:
--   Cnt Not Int W: loc Gen of
-- statement:
--   The Cnt Not Int W construction uses the loc Gen of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/RingInverseAlgebraMap.lean#L115-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/RingInverseAlgebraMap.lean#L115-L160

import Mathlib
import Definitions.hex_74.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_LGDefs
import Definitions.hex_5a.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_RingInverseAlgebraMap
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
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.CntNotIntW.locGen_of (hD : LocDiff) (hP : DualPow) : LocGen := by sorry
