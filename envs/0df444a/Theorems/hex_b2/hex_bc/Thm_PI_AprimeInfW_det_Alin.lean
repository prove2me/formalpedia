-- Prove2me | Theorems.hex_b2.hex_bc.Thm_PI_AprimeInfW_det_Alin
-- name    : PI.AprimeInfW.det_Alin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:25:39.450781+00:00
-- url     : https://prove2.me/theorems/b2bc58b4-a553-5d0f-aa8b-fd1f533d8f6c
-- title:
--   Aprime Inf W: det Alin
-- statement:
--   The Aprime Inf W construction uses the det Alin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/DensMuF.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/DensMuF.lean#L29-L30

import Mathlib
import Definitions.hex_ee.hex_71.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_DensMuP
import Definitions.hex_c4.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_DensMuF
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
open scoped TensorProduct RealInnerProductSpace FourierTransform
open MeasureTheory NumberField Topology Set Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.TypedSets
  Formalism.L2.SG.Sub Matrix
variable {D : D7} (X : HidaSetting D)
open Classical

theorem PI.AprimeInfW.det_Alin : LinearMap.det (Alin X) = (matI X).det := by sorry
