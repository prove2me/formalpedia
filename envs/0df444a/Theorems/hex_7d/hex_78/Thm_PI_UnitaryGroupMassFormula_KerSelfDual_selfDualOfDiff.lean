-- Prove2me | Theorems.hex_7d.hex_78.Thm_PI_UnitaryGroupMassFormula_KerSelfDual_selfDualOfDiff
-- name    : PI.UnitaryGroupMassFormula.KerSelfDual.selfDualOfDiff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T05:39:46.007566+00:00
-- url     : https://prove2.me/theorems/7d78d89d-3e66-49da-a2c0-a02e7b082545
-- title:
--   Ker Self Dual: self Dual Of Diff
-- statement:
--   The Ker Self Dual construction uses the self Dual Of Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SelfDualDifferent/SelfDualOfDiff.lean#L10-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SelfDualDifferent/SelfDualOfDiff.lean#L10-L39

import Mathlib
import Definitions.hex_03.hex_01.Def_Formalism_PeriodIntegrals_SelfDualOfDiff
import Definitions.hex_bb.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SelfDualDifferent_Imports
import Definitions.hex_70.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SelfDualDifferent_SelfDualOfDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.KerSelfDual

theorem PI.UnitaryGroupMassFormula.KerSelfDual.selfDualOfDiff : PI.KerIso.SelfDualOfDiff := by sorry
