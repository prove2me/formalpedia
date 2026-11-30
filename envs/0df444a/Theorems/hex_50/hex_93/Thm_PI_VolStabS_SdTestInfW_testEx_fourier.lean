-- Prove2me | Theorems.hex_50.hex_93.Thm_PI_VolStabS_SdTestInfW_testEx_fourier
-- name    : PI.VolStabS.SdTestInfW.testEx_fourier
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:01:24.126297+00:00
-- url     : https://prove2.me/theorems/50939341-f210-5c12-9986-ee0fbeb3961d
-- title:
--   Sd Test Inf W: test Ex fourier
-- statement:
--   The Sd Test Inf W construction uses the test Ex fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/SdTestInf.lean#L159-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/SdTestInf.lean#L159-L187

import Mathlib
import Definitions.hex_50.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SdUniq
import Definitions.hex_5b.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfAll
import Definitions.hex_7b.hex_2a.Def_Lemmata_FunctionAtZero_FZero
import Definitions.hex_bf.hex_49.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SdTestInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open PI.VolStabS.SdTestInfW
open MeasureTheory Complex Filter Topology
open scoped RealInnerProductSpace FourierTransform SchwartzMap ContDiff
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

theorem PI.VolStabS.SdTestInfW.testEx_fourier (μ : Measure W) [μ.IsAddHaarMeasure] (A : W ≃L[ℝ] W) :
    SdUniqW.TestEx μ (fun x y => (Real.fourierChar ⟪x, A y⟫ : ℂ)) := by sorry
