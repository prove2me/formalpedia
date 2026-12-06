-- Prove2me | Theorems.hex_61.hex_c2.Thm_GlobalTheory_DetScale_integral_comp_linearEquiv
-- name    : GlobalTheory.DetScale.integral_comp_linearEquiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T18:46:41.119105+00:00
-- url     : https://prove2.me/theorems/61c2d044-b06f-5a08-aa18-5c6fc8e85971
-- title:
--   Det Scale: integral comp linear Equiv
-- statement:
--   The Det Scale construction uses the integral comp linear Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCompLinearMapMatrixNonarchLocalField.lean#L15-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCompLinearMapMatrixNonarchLocalField.lean#L15-L65

import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_d7.hex_d1.Def_GroundTheory_AutomorphicForms_MeasuresModulus
import Definitions.hex_7f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompLinearMapMatrixNonarchLocalField
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open MeasureTheory
open scoped NNReal Pointwise
open GlobalTheory GlobalTheory.DetScale

theorem GlobalTheory.DetScale.integral_comp_linearEquiv {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {V : Type} [AddCommGroup V] [Module k V] [Module.Finite k V] [TopologicalSpace V] [IsModuleTopology k V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] (L : V ≃ₗ[k] V) (f : V → ℂ) :
    ∫ y, f (L y) ∂μ = (((distribHaarChar k (LinearEquiv.det L) : ℝ≥0) : ℝ) : ℂ)⁻¹ * ∫ y, f y ∂μ := by sorry
