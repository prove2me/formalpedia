-- Prove2me | Theorems.hex_84.hex_4c.Thm_PI_UnitaryGroupMassFormula_GsFr_esI_hi
-- name    : PI.UnitaryGroupMassFormula.GsFr.esI_hi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:00:28.043698+00:00
-- url     : https://prove2.me/theorems/844c68cc-d567-4b13-b4a2-3be56094106c
-- title:
--   Gs Fr: es I hi
-- statement:
--   The Gs Fr construction uses the es I hi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/XiHermitianCofactorDet.lean#L153-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/XiHermitianCofactorDet.lean#L153-L159

import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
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

theorem PI.UnitaryGroupMassFormula.GsFr.esI_hi {ξ : Fin (2 * r + k + 1) → ℂ} (hX : ∀ a : Fin r, ξ (esI k r a) = 0) :
    ∀ i : Fin (2 * r + k + 1), r + k < i.val → ξ i = 0 := by sorry
