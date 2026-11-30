-- Prove2me | Theorems.hex_53.hex_3f.Thm_P2M_PI_FRS_coefX_low__8e941bf1c23c
-- name    : P2M_PI_FRS_coefX_low__8e941bf1c23c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:44:59.064412+00:00
-- url     : https://prove2.me/theorems/533fa89c-8e2c-4062-9f72-10ab2a2a649e
-- title:
--   P2 M PI FRS coef X low  8e941bf1c23c: P2 M PI FRS coef X low  8e941bf1c23c
-- statement:
--   The P2 M PI FRS coef X low  8e941bf1c23c construction uses the P2 M PI FRS coef X low  8e941bf1c23c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/CoefXOfMem.lean#L47-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/CoefXOfMem.lean#L47-L67

import Mathlib
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
import Definitions.hex_38.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CoefXOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.FRS
open NumberField Formalism.BasicNotions Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}

theorem P2M_PI_FRS_coefX_low__8e941bf1c23c (F : FlagG S r T) (a : ℕ) (x : S.V) (k : Fin r) (hx : x ∈ F.Xa a)
    (hk : a ≤ k.val) : F.coefX x k = 0 := by sorry

alias «PI».«FRS».«coefX_low'» := P2M_PI_FRS_coefX_low__8e941bf1c23c
