-- Prove2me | Theorems.hex_5a.hex_63.Thm_PI_UnitaryGroupMassFormula_GsFr_lift_X
-- name    : PI.UnitaryGroupMassFormula.GsFr.lift_X
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:19:45.464658+00:00
-- url     : https://prove2.me/theorems/5a63bd3d-2dc6-5c4b-9314-67646f66d7ac
-- title:
--   Gs Fr: lift X
-- statement:
--   The Gs Fr construction uses the lift X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/WbPartOfInWb.lean#L178-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/WbPartOfInWb.lean#L178-L206

import Definitions.hex_86.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_PhiMulVec
import Definitions.hex_22.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_WbPartOfInWb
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
variable {k r : ℕ}

theorem PI.UnitaryGroupMassFormula.GsFr.lift_X {z z' : Fin (2 * r + k + 1) → ℂ} (D0 : GfBaseD k r z z') {y : B.Mat k r}
    (hy : y ∈ B.GV k r) {t : ℝ} (hom' : omW' k r z z' y = (t : ℂ) • D0.nu') {u : Fin (2 * r + k + 1) → ℂ}
    (hu : u ∈ D0.U0) : Lm k r z z' y *ᵥ u - u ∈ Xsp k r := by sorry
