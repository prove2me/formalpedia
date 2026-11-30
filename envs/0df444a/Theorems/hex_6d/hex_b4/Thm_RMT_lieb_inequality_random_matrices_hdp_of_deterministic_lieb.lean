-- Prove2me | Theorems.hex_6d.hex_b4.Thm_RMT_lieb_inequality_random_matrices_hdp_of_deterministic_lieb
-- name    : RMT.lieb_inequality_random_matrices_hdp_of_deterministic_lieb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:27:13.219526+00:00
-- url     : https://prove2.me/theorems/6db4742a-6fcb-5ecf-91a4-68b8eeff4b47
-- title:
--   RMT: lieb inequality random matrices hdp of deterministic lieb
-- statement:
--   HDP Lemma 5.4.9 follows from deterministic Lieb concavity and Jensen's inequality on the
--   positive-definite cone.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Lieb.lean#L310-L317
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Lieb.lean#L310-L317

import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
set_option autoImplicit false
open MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator
open scoped Topology
open NormedSpace
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
variable {n : Type*}
variable [Fintype n]
variable [DecidableEq n]

theorem RMT.lieb_inequality_random_matrices_hdp_of_deterministic_lieb
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Matrix n n ℝ) (Z : Ω → Matrix n n ℝ) :
    lieb_inequality_random_matrices_hdp μ H Z := by sorry
