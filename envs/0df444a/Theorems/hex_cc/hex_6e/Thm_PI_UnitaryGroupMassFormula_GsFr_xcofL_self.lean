-- Prove2me | Theorems.hex_cc.hex_6e.Thm_PI_UnitaryGroupMassFormula_GsFr_xcofL_self
-- name    : PI.UnitaryGroupMassFormula.GsFr.xcofL_self
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:33:23.183074+00:00
-- url     : https://prove2.me/theorems/cc6e9726-97ae-54d1-8cf7-976c556ba3e1
-- title:
--   Gs Fr: xcof L self
-- statement:
--   The Gs Fr construction uses the xcof L self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/XiHermitianCofactorDet.lean#L250-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/XiHermitianCofactorDet.lean#L250-L266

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

theorem PI.UnitaryGroupMassFormula.GsFr.xcofL_self {z z' : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (y : B.Mat k r) :
    herm (Hpk k r) (xcofL k r z z' y) (xcofL k r z z' y) =
      star ((Zhat k r z z' y).adjugate (Fin.last r) (Fin.last r)) *
        ((Zhat k r z z' y).adjugate (Fin.last r) (Fin.last r) * herm (Hpk k r) z z) := by sorry
