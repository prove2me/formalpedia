-- Prove2me | Theorems.hex_81.hex_b5.Thm_PI_TOW_LiftW_opWord_append
-- name    : PI.TOW.LiftW.opWord_append
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T05:37:04.517344+00:00
-- url     : https://prove2.me/theorems/81b545f3-10c9-5a69-9af9-d9d4c5f77568
-- title:
--   Lift W: op Word append
-- statement:
--   The Lift W construction uses the op Word append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TensorOperator/NotMemVarsEmbS.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TensorOperator/NotMemVarsEmbS.lean#L57-L59

import Definitions.hex_cf.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TensorOperator_Development
import Definitions.hex_17.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TensorOperator_NotMemVarsEmbS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open PI PI.TOW PI.TOW.LiftW
open PI.TO PI.TOW
variable {K : Type} [CommRing K] {n' k : ℕ}

theorem PI.TOW.LiftW.opWord_append (l₁ l₂ : List (Fin n' × (Fin k × Fin k))) (f : MvPolynomial (Fin n' × Fin k) K) :
    opWord (l₁ ++ l₂) f = opWord l₁ (opWord l₂ f) := by sorry
