-- Prove2me | Theorems.hex_ca.hex_a8.Thm_P2M_PI_UnitaryGroupMassFormula_BetaIndep_Ylift__le_orth_af7bd04ce2c7
-- name    : P2M_PI_UnitaryGroupMassFormula_BetaIndep_Ylift__le_orth_af7bd04ce2c7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:37:46.338191+00:00
-- url     : https://prove2.me/theorems/caa8853e-bb0a-58e9-b934-d60afc7b89be
-- title:
--   P2 M PI Unitary Group Mass Formula Beta Indep Ylift  le orth af7bd04ce2c7: P2 M PI Unitary Group Mass Formula Beta Indep Ylift  le orth af7bd04ce2c7
-- statement:
--   The P2 M PI Unitary Group Mass Formula Beta Indep Ylift  le orth af7bd04ce2c7 construction uses the P2 M PI Unitary Group Mass Formula Beta Indep Ylift  le orth af7bd04ce2c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaIndependence/YliftLeOrth.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaIndependence/YliftLeOrth.lean#L26-L30

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_79.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaIndependence_YliftLeOrth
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
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaIndep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem P2M_PI_UnitaryGroupMassFormula_BetaIndep_Ylift__le_orth_af7bd04ce2c7 (Λ : Submodule (𝓞 E) S.V) {T T' : E}
    (F : LFlag S r T) (F' : LFlag S r T') : Ylift' Λ F F' ≤ orth S (Xsp F') := by sorry

alias «PI».«UnitaryGroupMassFormula».«BetaIndep».«Ylift'_le_orth» := P2M_PI_UnitaryGroupMassFormula_BetaIndep_Ylift__le_orth_af7bd04ce2c7
