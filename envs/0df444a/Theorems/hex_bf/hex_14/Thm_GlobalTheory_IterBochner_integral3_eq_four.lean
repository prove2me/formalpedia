-- Prove2me | Theorems.hex_bf.hex_14.Thm_GlobalTheory_IterBochner_integral3_eq_four
-- name    : GlobalTheory.IterBochner.integral3_eq_four
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:44:33.203505+00:00
-- url     : https://prove2.me/theorems/bf14f674-16b5-52d0-b346-3379b6bdb040
-- title:
--   Iter Bochner: integral3 eq four
-- statement:
--   The Iter Bochner construction uses the integral3 eq four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarUnfoldingMeasure.lean#L91-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarUnfoldingMeasure.lean#L91-L115

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_f5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingMeasure
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IterBochner

theorem GlobalTheory.IterBochner.integral3_eq_four {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] (μX : Measure X)
    (μY : Measure Y) (μZ : Measure Z) [SFinite μY] [SFinite μZ] (q : X → Y → Z → ℂ)
    (hq : Measurable fun p : X × Y × Z => q p.1 p.2.1 p.2.2)
    (hfin : ∫⁻ x, ∫⁻ y, ∫⁻ z, ‖q x y z‖ₑ ∂μZ ∂μY ∂μX < ⊤) :
    ∫ x, ∫ y, ∫ z, q x y z ∂μZ ∂μY ∂μX =
      (((∫⁻ x, ∫⁻ y, ∫⁻ z, ENNReal.ofReal (q x y z).re ∂μZ ∂μY ∂μX).toReal -
        (∫⁻ x, ∫⁻ y, ∫⁻ z, ENNReal.ofReal (-(q x y z).re) ∂μZ ∂μY ∂μX).toReal : ℝ) : ℂ) +
      (((∫⁻ x, ∫⁻ y, ∫⁻ z, ENNReal.ofReal (q x y z).im ∂μZ ∂μY ∂μX).toReal -
        (∫⁻ x, ∫⁻ y, ∫⁻ z, ENNReal.ofReal (-(q x y z).im) ∂μZ ∂μY ∂μX).toReal : ℝ) : ℂ) * Complex.I := by sorry
