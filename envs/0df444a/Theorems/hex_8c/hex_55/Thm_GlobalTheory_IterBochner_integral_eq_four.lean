-- Prove2me | Theorems.hex_8c.hex_55.Thm_GlobalTheory_IterBochner_integral_eq_four
-- name    : GlobalTheory.IterBochner.integral_eq_four
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:45:59.166594+00:00
-- url     : https://prove2.me/theorems/8c55be77-c8f7-5d2d-a6d3-1a7c77793cd2
-- title:
--   Iter Bochner: integral eq four
-- statement:
--   The Iter Bochner construction uses the integral eq four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarUnfoldingMeasure.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarUnfoldingMeasure.lean#L27-L34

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

theorem GlobalTheory.IterBochner.integral_eq_four {Z : Type} [MeasurableSpace Z] (ν : Measure Z) (q : Z → ℂ) (hq : Measurable q)
    (hfin : ∫⁻ z, ‖q z‖ₑ ∂ν < ⊤) :
    ∫ z, q z ∂ν = (((∫⁻ z, ENNReal.ofReal (q z).re ∂ν).toReal - (∫⁻ z, ENNReal.ofReal (-(q z).re) ∂ν).toReal : ℝ) : ℂ) +
      (((∫⁻ z, ENNReal.ofReal (q z).im ∂ν).toReal - (∫⁻ z, ENNReal.ofReal (-(q z).im) ∂ν).toReal : ℝ) : ℂ) * Complex.I := by sorry
