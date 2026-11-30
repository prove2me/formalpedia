-- Prove2me | Theorems.hex_b7.hex_61.Thm_PI_SSAscent_UnitaryGroupMassFormula_isInv_restrict
-- name    : PI.SSAscent.UnitaryGroupMassFormula.isInv_restrict
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T17:55:28.710025+00:00
-- url     : https://prove2.me/theorems/b7615605-1464-4dd0-8d11-00025d05ef4b
-- title:
--   Unitary Group Mass Formula: is Inv restrict
-- statement:
--   The Unitary Group Mass Formula construction uses the is Inv restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemisimpleTraceForm/IsSemisimpleOfIsSSRep.lean#L63-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemisimpleTraceForm/IsSemisimpleOfIsSSRep.lean#L63-L70

import Mathlib
import Definitions.hex_8c.hex_80.Def_Formalism_PeriodIntegrals_SSAscent
import Definitions.hex_96.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_TraceNilStep
import Definitions.hex_a3.hex_cf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_IsSemisimpleOfIsSSRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.SSAscent PI.SSAscent.UnitaryGroupMassFormula
open PI.SSAscent
open Matrix
variable {k : Type} [Field k] {a : ℕ}

theorem PI.SSAscent.UnitaryGroupMassFormula.isInv_restrict {Γ : Type} [Group Γ] (ρ : Γ →* GL (Fin a) k)
    (N : Submodule (imAlg ρ) (Fin a → k)) : IsInv ρ (N.restrictScalars k) := by sorry
