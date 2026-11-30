-- Prove2me | Theorems.hex_af.hex_63.Thm_HansonWright_mgf_id_map_eq
-- name    : HansonWright.mgf_id_map_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:41:03.955391+00:00
-- url     : https://prove2.me/theorems/af6389b3-34d8-5132-90d8-9014c370a27d
-- title:
--   Hanson Wright: mgf id map eq
-- statement:
--   The MGF of the identity under a push-forward law is the MGF of the original variable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2239-L2244
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2239-L2244

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]

theorem HansonWright.mgf_id_map_eq {μ : Measure Ω} {X : Ω → ℝ}
    (hX : AEMeasurable X μ) (t : ℝ) :
    mgf id (μ.map X) t = mgf X μ t := by sorry
