-- Prove2me | Theorems.hex_8e.hex_a8.Thm_OAI_ActualEisensteinCubic_actual_oscillatory_sum_eq_binary
-- name    : OAI.ActualEisensteinCubic.actual_oscillatory_sum_eq_binary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T06:25:22.135654+00:00
-- url     : https://prove2.me/theorems/8ea8882e-41d8-4d93-9248-e34663daf0c3
-- title:
--   Actual Eisenstein Cubic: actual oscillatory sum eq binary
-- statement:
--   The Actual Eisenstein Cubic construction uses the actual oscillatory sum eq binary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Poisson/OscillatoryGaussian.lean#L230-L268
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Poisson/OscillatoryGaussian.lean#L230-L268

import Definitions.hex_5b.hex_e3.Def_OAI_NumberTheory_DirichletL_Poisson_GaussianMoments
import Definitions.hex_2a.hex_bd.Def_OAI_NumberTheory_DirichletL_Poisson_OscillatoryGaussian
set_option autoImplicit false
open OAI
noncomputable section
open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open OAI.ActualEisensteinCubic
open EisensteinEmbedding ConcreteTraceCRT Complex

theorem OAI.ActualEisensteinCubic.actual_oscillatory_sum_eq_binary
    (a b : ℤ) (hc : ActualEisensteinCoordinates.eval a b ≠ 0)
    (η : ℝ) :
    let c : O := ActualEisensteinCoordinates.eval a b
    (∑' z : O,
      (eisTraceModChar ShortDraftTrace.breveE
        ConcreteBreveE.breveE_period_coordinates c hc)
        (Ideal.Quotient.mk (Ideal.span {c}) z ^ 2) *
      Complex.exp (-(Real.pi : ℂ) * (η : ℂ) *
        (‖eisEmbedding z‖ ^ 2 : ℂ))) =
      ∑' p : ℤ × ℤ,
        RankTwoComplex.binaryGaussian
          (OscSpecial.A η (a : ℝ) (b : ℝ))
          (OscSpecial.B η (a : ℝ) (b : ℝ))
          (OscSpecial.D η (a : ℝ) (b : ℝ)) p := by sorry
