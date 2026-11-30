-- Prove2me | Theorems.hex_5a.hex_fa.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_X_apply
-- name    : PI.UnitaryGroupMassFormula.DLm.NBk.X_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:32:33.033648+00:00
-- url     : https://prove2.me/theorems/5afa170d-50aa-5bca-9e14-3f7f4b0399b2
-- title:
--   NBk: X apply
-- statement:
--   The NBk construction uses the X apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PFibreBoundV.lean#L198-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PFibreBoundV.lean#L198-L201

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm
open PI.UnitaryGroupMassFormula.DLm.NBk
variable {k r : ℕ}
variable (Bm : Matrix (Fin r) (Fin (k + 1)) ℂ) (S : Matrix (Fin r) (Fin r) ℂ)

theorem PI.UnitaryGroupMassFormula.DLm.NBk.X_apply (a b : Fin r) :
    (Bm * Matrix.diagonal (hW k) * Bmᴴ) a b = ∑ j, Bm a j * hW k j * star (Bm b j) := by sorry
