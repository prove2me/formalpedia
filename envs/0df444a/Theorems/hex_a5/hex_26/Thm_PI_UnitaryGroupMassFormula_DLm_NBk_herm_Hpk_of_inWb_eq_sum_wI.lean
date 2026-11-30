-- Prove2me | Theorems.hex_a5.hex_26.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_herm_Hpk_of_inWb_eq_sum_wI
-- name    : PI.UnitaryGroupMassFormula.DLm.NBk.herm_Hpk_of_inWb_eq_sum_wI
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:56:17.51547+00:00
-- url     : https://prove2.me/theorems/a526fe7a-7b74-5b3f-b9be-fc664bdb140d
-- title:
--   NBk: herm Hpk of in Wb eq sum w I
-- statement:
--   The NBk construction uses the herm Hpk of in Wb eq sum w I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PFibreBoundV.lean#L259-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PFibreBoundV.lean#L259-L264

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

theorem PI.UnitaryGroupMassFormula.DLm.NBk.herm_Hpk_of_inWb_eq_sum_wI {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (v : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) v z = ∑ j, star (z (wI k r j)) * (hW k j * v (wI k r j)) := by sorry
