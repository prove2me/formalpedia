-- Prove2me | Theorems.hex_d2.hex_e0.Thm_PI_UnitaryGroupMassFormula_GsFr_s_prW
-- name    : PI.UnitaryGroupMassFormula.GsFr.s_prW
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:36:08.003052+00:00
-- url     : https://prove2.me/theorems/d2e019b0-72f4-478b-bddb-298c45d54072
-- title:
--   Gs Fr: s pr W
-- statement:
--   The Gs Fr construction uses the s pr W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/SMulVec.lean#L106-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/SMulVec.lean#L106-L109

import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
import Definitions.hex_9b.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_SMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
variable {k r : ℕ}

theorem PI.UnitaryGroupMassFormula.GsFr.s_prW (z : Fin (2 * r + k + 1) → ℂ) {v : E → Fin (2 * r + k + 1) → ℂ} (hv : Sm v s) :
    Sm (fun x => prW k r z (v x)) s := by sorry
