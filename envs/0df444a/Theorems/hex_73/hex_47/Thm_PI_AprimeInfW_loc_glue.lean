-- Prove2me | Theorems.hex_73.hex_47.Thm_PI_AprimeInfW_loc_glue
-- name    : PI.AprimeInfW.loc_glue
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:22:13.128973+00:00
-- url     : https://prove2.me/theorems/7347ca32-3100-5968-a4a7-396060567a39
-- title:
--   Aprime Inf W: loc glue
-- statement:
--   The Aprime Inf W construction uses the loc glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/TupCut.lean#L48-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/TupCut.lean#L48-L74

import Mathlib
import Definitions.hex_77.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GoodChartExOfStd
import Definitions.hex_25.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_MatNDHHolds
import Definitions.hex_62.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_DensNu
import Definitions.hex_c4.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_UnitsOpenTens
import Definitions.hex_cb.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstTestOfPolarWh
import Definitions.hex_b0.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_TupCut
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
open MeasureTheory Topology Filter Metric Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct

theorem PI.AprimeInfW.loc_glue {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (f : E → F) (z0 : E) (Φ : E ≃L[ℝ] F)
    (h1 : ContDiffAt ℝ 1 f z0) (hd : fderiv ℝ f z0 = (Φ : E →L[ℝ] F)) :
    ∃ U ∈ 𝓝 z0, (∀ z ∈ U, HasFDerivWithinAt (Φ.symm ∘ f) ((Φ.symm : F →L[ℝ] E).comp (fderiv ℝ f z)) U z) ∧
      Set.InjOn (Φ.symm ∘ f) U ∧
      ContinuousAt (fun z => |((Φ.symm : F →L[ℝ] E).comp (fderiv ℝ f z)).det|) z0 ∧
      (Φ.symm : F →L[ℝ] E).comp (fderiv ℝ f z0) = ContinuousLinearMap.id ℝ E := by sorry
