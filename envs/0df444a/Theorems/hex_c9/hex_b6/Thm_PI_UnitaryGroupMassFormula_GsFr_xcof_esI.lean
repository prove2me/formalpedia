-- Prove2me | Theorems.hex_c9.hex_b6.Thm_PI_UnitaryGroupMassFormula_GsFr_xcof_esI
-- name    : PI.UnitaryGroupMassFormula.GsFr.xcof_esI
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:52:33.222252+00:00
-- url     : https://prove2.me/theorems/c9b61a1c-606b-5fa9-8768-8fbf5ae90f91
-- title:
--   Gs Fr: xcof es I
-- statement:
--   The Gs Fr construction uses the xcof es I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/HermBvecEI.lean#L125-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/HermBvecEI.lean#L125-L135

import Definitions.hex_e0.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_MemXspIff
import Definitions.hex_a0.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HermBvecEI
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
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}

theorem PI.UnitaryGroupMassFormula.GsFr.xcof_esI (z z' : Fin (2 * r + k + 1) → ℂ) (y : B.Mat k r) (a : Fin r) :
    xcof k r z z' y (esI k r a) = 0 := by sorry
