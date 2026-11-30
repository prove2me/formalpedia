-- Prove2me | Theorems.hex_c6.hex_67.Thm_SYK_CLT_interactionOperator_trace_eq_zero
-- name    : SYK.CLT.interactionOperator_trace_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:02:26.965789+00:00
-- url     : https://prove2.me/theorems/c6675f58-3b63-58d1-814d-dd47973420ff
-- title:
--   CLT: interaction Operator trace eq zero
-- statement:
--   Every interaction of positive even degree has zero matrix trace in any
--   finite-dimensional Majorana representation.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/FiniteModel.lean#L122-L141
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/FiniteModel.lean#L122-L141

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator
open SYK SYK.CLT
variable {d : Type*} [Fintype d] [DecidableEq d]

theorem SYK.CLT.interactionOperator_trace_eq_zero (P : Params)
    (M : MajoranaSystem P.N (Matrix d d ℂ))
    (s : InteractionIndex P.N P.q) :
    Matrix.trace (M.interactionOperator s) = 0 := by sorry
