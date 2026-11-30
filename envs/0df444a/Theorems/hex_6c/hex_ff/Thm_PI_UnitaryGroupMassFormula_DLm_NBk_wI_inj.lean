-- Prove2me | Theorems.hex_6c.hex_ff.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_wI_inj
-- name    : PI.UnitaryGroupMassFormula.DLm.NBk.wI_inj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:22:34.547359+00:00
-- url     : https://prove2.me/theorems/6cffe2af-9d6c-5d4b-ae70-055ff1f58366
-- title:
--   NBk: w I inj
-- statement:
--   The NBk construction uses the w I inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PFibreBoundV.lean#L116-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PFibreBoundV.lean#L116-L118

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

theorem PI.UnitaryGroupMassFormula.DLm.NBk.wI_inj (i j : Fin (k + 1)) : wI k r i = wI k r j ↔ i = j := by sorry
