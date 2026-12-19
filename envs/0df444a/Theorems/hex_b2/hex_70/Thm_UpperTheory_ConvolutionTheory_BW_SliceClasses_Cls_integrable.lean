-- Prove2me | Theorems.hex_b2.hex_70.Thm_UpperTheory_ConvolutionTheory_BW_SliceClasses_Cls_integrable
-- name    : UpperTheory.ConvolutionTheory.BW.SliceClasses.Cls.integrable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:51:33.130001+00:00
-- url     : https://prove2.me/theorems/b270bf00-f78f-5351-a3a0-3afc9aac0d0a
-- title:
--   Cls: integrable
-- statement:
--   The Cls construction uses the integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/IntegrableChart.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/IntegrableChart.lean#L23-L26

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_5d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAutomorphicFormIntegral
import Definitions.hex_a3.hex_b0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_IntegrableChart
import Theorems.hex_e6.hex_25.Thm_GlobalTheory_Cusp_Cocompact_integrable
import Theorems.hex_73.hex_92.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_integrable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField GlobalTheory.CuspRep GlobalTheory.ConstTermSmooth UpperTheory.V.Cm
open scoped ContDiff
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.BW UpperTheory.ConvolutionTheory.BW.SliceClasses
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
  {Y : Type} [MeasurableSpace Y] (ν : Measure Y) (p : Y → GA E a) (w : Y → ℂ)
variable {ν p w} {Gd : Sm E a → Prop} [IsFiniteMeasure ν]

theorem UpperTheory.ConvolutionTheory.BW.SliceClasses.Cls.integrable (h : Cls ν p w Gd) {F : Sm E a} (hF : Gd F) (g : GA E a) :
    Integrable (fun y => F.1 (p y * g) * w y) ν := by sorry
