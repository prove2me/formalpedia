-- Prove2me | Theorems.hex_60.hex_52.Thm_PI_AprimeInfW_inner_Alin
-- name    : PI.AprimeInfW.inner_Alin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:25:50.040631+00:00
-- url     : https://prove2.me/theorems/6052a3fe-a775-53b1-8d89-2c73ce629b64
-- title:
--   Aprime Inf W: inner Alin
-- statement:
--   The Aprime Inf W construction uses the inner Alin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/DensMuF.lean#L32-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/DensMuF.lean#L32-L44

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

theorem PI.AprimeInfW.inner_Alin (x y : EuclideanSpace ℝ (KapI X)) : ⟪x, Alin X y⟫ = betaI X x y := by sorry
