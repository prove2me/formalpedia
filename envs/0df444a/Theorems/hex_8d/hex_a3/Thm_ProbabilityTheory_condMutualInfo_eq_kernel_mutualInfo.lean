-- Prove2me | Theorems.hex_8d.hex_a3.Thm_ProbabilityTheory_condMutualInfo_eq_kernel_mutualInfo
-- name    : ProbabilityTheory.condMutualInfo_eq_kernel_mutualInfo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T14:59:25.103807+00:00
-- url     : https://prove2.me/theorems/8da376f8-4235-4bc6-8029-935c43766dd8
-- title:
--   Probability Theory: cond Mutual Info eq kernel mutual Info
-- statement:
--   The conditional mutual information agrees with the information of the conditional
--   kernel.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/ZhangYeungInequality/PFR/ForMathlib/Entropy/Basic.lean#L943-L969
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/ZhangYeungInequality/PFR/ForMathlib/Entropy/Basic.lean#L943-L969

module
public import Definitions.hex_77.hex_84.Def_LeanPool_ZhangYeungInequality_PFR_ForMathlib_ConditionalIndependence
public import Definitions.hex_e1.hex_bd.Def_LeanPool_ZhangYeungInequality_PFR_ForMathlib_Entropy_Kernel_MutualInfo
public import Definitions.hex_e0.hex_d3.Def_LeanPool_ZhangYeungInequality_PFR_ForMathlib_Uniform
public import Definitions.hex_18.hex_a0.Def_LeanPool_ZhangYeungInequality_PFR_Mathlib_MeasureTheory_Measure_Prod
public import Definitions.hex_da.hex_83.Def_LeanPool_ZhangYeungInequality_PFR_Mathlib_Probability_ConditionalProbability
public import Definitions.hex_9c.hex_a7.Def_LeanPool_ZhangYeungInequality_PFR_Mathlib_Probability_Independence_Basic
public import Definitions.hex_2f.hex_f1.Def_LeanPool_ZhangYeungInequality_PFR_ForMathlib_Entropy_Basic
set_option autoImplicit true
@[expose] public section
public section
open Function MeasureTheory Measure Real
open scoped ENNReal NNReal Topology ProbabilityTheory ZhangYeungPFR
open ProbabilityTheory
variable {Ω S T U T' : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace U]
  {X : Ω → S} {Y : Ω → T} {Z : Ω → U} {μ : Measure Ω}
variable [MeasurableSpace T]
variable [MeasurableSingletonClass S] [MeasurableSingletonClass T]
variable [Countable S] [Countable T]
variable [Countable U] [MeasurableSingletonClass U] [Nonempty S] [Nonempty T]

theorem ProbabilityTheory.condMutualInfo_eq_kernel_mutualInfo
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ] [FiniteRange Z] :
    I[X : Y | Z; μ] = Ik[condDistrib (⟨X, Y⟩) Z μ, μ.map Z] := by sorry
