-- Prove2me | Theorems.hex_81.hex_46.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_isK_mul
-- name    : PI.UnitaryGroupMassFormula.UnimodLocStd.isK_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T22:04:25.47622+00:00
-- url     : https://prove2.me/theorems/8146c15a-5fa7-4b3d-bafb-877fc0c9d373
-- title:
--   Unimod Loc Std: is K mul
-- statement:
--   The Unimod Loc Std construction uses the is K mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnimodularLocalStandard/IsKTheta.lean#L62-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnimodularLocalStandard/IsKTheta.lean#L62-L68

import Definitions.hex_e4.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_SelfDualStd
import Definitions.hex_19.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_IsKTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UnimodLocStd
open PI.ULS
variable (b : ℤ) (d : ℕ)
variable {b d}
variable {e : ℤ} (hn : cmTheta b d * (b - cmTheta b d) = (e : ℂ))
include hn

theorem PI.UnitaryGroupMassFormula.UnimodLocStd.isK_mul {t t' : ℂ} (h : IsK b d t) (h' : IsK b d t') : IsK b d (t * t') := by sorry
