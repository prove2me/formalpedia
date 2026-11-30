-- Prove2me | Theorems.hex_74.hex_48.Thm_PI_UnitaryGroupMassFormula_GsFr_Am_fix
-- name    : PI.UnitaryGroupMassFormula.GsFr.Am_fix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:56:25.583163+00:00
-- url     : https://prove2.me/theorems/7448a5f6-1041-5a56-adda-aece50b440d1
-- title:
--   Gs Fr: Am fix
-- statement:
--   The Gs Fr construction uses the Am fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/WbPartOfInWb.lean#L153-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/WbPartOfInWb.lean#L153-L157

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

theorem PI.UnitaryGroupMassFormula.GsFr.Am_fix (z z' nu : Fin (2 * r + k + 1) → ℂ) (M : B.Mat k r) {v : Fin (2 * r + k + 1) → ℂ}
    (hv : prW k r z v = 0) : Am k r z z' nu M *ᵥ v = v := by sorry
