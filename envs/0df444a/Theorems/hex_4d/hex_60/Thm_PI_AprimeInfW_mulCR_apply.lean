-- Prove2me | Theorems.hex_4d.hex_60.Thm_PI_AprimeInfW_mulCR_apply
-- name    : PI.AprimeInfW.mulCR_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:17:18.743013+00:00
-- url     : https://prove2.me/theorems/4d600aaf-5cb7-51b4-8be6-2c3a9530203b
-- title:
--   Aprime Inf W: mul CR apply
-- statement:
--   The Aprime Inf W construction uses the mul CR apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/NormSqDetOfUnitary.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/NormSqDetOfUnitary.lean#L33-L37

import Mathlib
import Definitions.hex_48.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceAll
import Definitions.hex_14.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_LamCut
import Definitions.hex_97.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_NormSqDetOfUnitary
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
open MeasureTheory Matrix
open scoped ENNReal NNReal
variable {n m : ℕ} {α β : Type} [Fintype α] [Fintype β]

theorem PI.AprimeInfW.mulCR_apply (c : Matrix (Fin n) (Fin n) ℂ) (y : EuclideanSpace ℝ (Fin n × Fin m × Bool)) :
    mulCR c y = reim (c * Matrix.of ((reimE (r := n) (m := m)).symm y)) := by sorry
