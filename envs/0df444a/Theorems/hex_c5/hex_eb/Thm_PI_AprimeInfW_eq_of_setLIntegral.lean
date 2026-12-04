-- Prove2me | Theorems.hex_c5.hex_eb.Thm_PI_AprimeInfW_eq_of_setLIntegral
-- name    : PI.AprimeInfW.eq_of_setLIntegral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:17.674653+00:00
-- url     : https://prove2.me/theorems/c5eb283d-c359-520f-b78e-042e6b2fe939
-- title:
--   Aprime Inf W: eq of set LIntegral
-- statement:
--   The Aprime Inf W construction uses the eq of set LIntegral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/ConstCut.lean#L58-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/ConstCut.lean#L58-L84

import Mathlib
import Definitions.hex_7e.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushCut
import Definitions.hex_b6.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstCut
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
open MeasureTheory Topology Filter Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct

theorem PI.AprimeInfW.eq_of_setLIntegral {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (ν : Measure Y) [ν.IsOpenPosMeasure] {x : Y} {Ω V : Set Y} (hΩ : Ω ∈ 𝓝 x) (hV : V ∈ 𝓝 x) (hVf : ν V < ⊤)
    {f₁ f₂ : Y → ENNReal} (h₁ : ContinuousAt f₁ x) (h₂ : ContinuousAt f₂ x)
    (h : ∀ S ⊆ Ω, MeasurableSet S → ∫⁻ y in S, f₁ y ∂ν = ∫⁻ y in S, f₂ y ∂ν) : f₁ x = f₂ x := by sorry
