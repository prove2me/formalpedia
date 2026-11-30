-- Prove2me | Theorems.hex_aa.hex_8f.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_se
-- name    : PI.UnitaryGroupMassFormula.DLm.NBk.nb_se
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:29:31.947491+00:00
-- url     : https://prove2.me/theorems/aa8f0e6f-8909-4ae0-bf62-8feb55dafde8
-- title:
--   NBk: nb se
-- statement:
--   The NBk construction uses the nb se property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PFibreBoundV.lean#L182-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PFibreBoundV.lean#L182-L183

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

theorem PI.UnitaryGroupMassFormula.DLm.NBk.nb_se (a b : Fin r) : unipotentBlockMatrix k r Bm S (esI k r a) (eI k r b) = 0 := by sorry
