-- Prove2me | Theorems.hex_d1.hex_44.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hpkVec
-- name    : Formalism.FourierDecayAlt.Q.LeftMultiplicationRule.hpkVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T16:46:24.038804+00:00
-- url     : https://prove2.me/theorems/d14400f1-3912-45b4-b5f9-b008d048cd11
-- title:
--   Left Multiplication Rule: hpk Vec
-- statement:
--   The Left Multiplication Rule construction uses the hpk Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LeftPhaseRule/LeftMultiplicationRule.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LeftPhaseRule/LeftMultiplicationRule.lean#L27-L29

import Definitions.hex_5f.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LeftPhaseRule_HasDerivAtPhase
import Definitions.hex_f2.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LeftPhaseRule_LeftMultiplicationRule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.QuantumDeterminants.WeylGroupFacts
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Q.LeftMultiplicationRule
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.Q.LeftMultiplicationRule.hpkVec (u : Fin (2 * r + k + 1) → ℂ) (s : Fin (2 * r + k + 1)) :
    (Hpk k r *ᵥ u) s = WeylGroupFacts.sgn k r s * u (tau k r s) := by sorry
