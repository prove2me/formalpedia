-- Prove2me | Theorems.hex_96.hex_cb.Thm_PI_UnitaryGroupMassFormula_BetaModX_xsp_le_orth
-- name    : PI.UnitaryGroupMassFormula.BetaModX.xsp_le_orth
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:53:26.432766+00:00
-- url     : https://prove2.me/theorems/96cb1ff6-8522-5663-8021-2cceb4fdc614
-- title:
--   Beta Mod X: xsp le orth
-- statement:
--   The Beta Mod X construction uses the xsp le orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/ModLatticeAbsoluteValue.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaModuloX/ModLatticeAbsoluteValue.lean#L16-L32

import Mathlib
import Definitions.hex_e0.hex_76.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_MinkFix
import Definitions.hex_c2.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_ModLatticeAbsoluteValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaModX
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.UnitaryGroupMassFormula.BetaModX.xsp_le_orth {T' : E} (F' : LFlag S r T') : Xsp F' ≤ orth S (Xsp F') := by sorry
