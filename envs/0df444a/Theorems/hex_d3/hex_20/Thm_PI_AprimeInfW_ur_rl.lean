-- Prove2me | Theorems.hex_d3.hex_20.Thm_PI_AprimeInfW_ur_rl
-- name    : PI.AprimeInfW.ur_rl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:58:52.659483+00:00
-- url     : https://prove2.me/theorems/d32087de-5fa4-5b6e-b998-76bead1e7375
-- title:
--   Aprime Inf W: ur rl
-- statement:
--   The Aprime Inf W construction uses the ur rl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PlaceV.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PlaceV.lean#L36-L36

import Mathlib
import Definitions.hex_75.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceCh
import Definitions.hex_09.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiInv
import Definitions.hex_5e.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Filter Metric Set Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
open scoped Matrix
variable {n : ℕ}

theorem PI.AprimeInfW.ur_rl (X : Matrix (Fin n) (Fin n) ℂ) : urM n (rlM n X) = X := by sorry
