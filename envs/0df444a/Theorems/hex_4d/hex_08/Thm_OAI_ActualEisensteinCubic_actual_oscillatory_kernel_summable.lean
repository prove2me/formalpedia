-- Prove2me | Theorems.hex_4d.hex_08.Thm_OAI_ActualEisensteinCubic_actual_oscillatory_kernel_summable
-- name    : OAI.ActualEisensteinCubic.actual_oscillatory_kernel_summable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T05:46:13.199238+00:00
-- url     : https://prove2.me/theorems/4d08390f-f25d-4173-af5e-b1c7c2474df4
-- title:
--   Actual Eisenstein Cubic: actual oscillatory kernel summable
-- statement:
--   The Actual Eisenstein Cubic construction uses the actual oscillatory kernel summable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/GaussianFiberMass.lean#L357-L371
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/GaussianFiberMass.lean#L357-L371

import Definitions.hex_87.hex_0e.Def_OAI_NumberTheory_DirichletL_GaussSum_GaussianDualLimit
import Definitions.hex_30.hex_d3.Def_OAI_NumberTheory_DirichletL_GaussSum_GaussianFiberMass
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
open OAI.ActualEisensteinCubic
open EisensteinEmbedding ConcreteTraceCRT Complex

theorem OAI.ActualEisensteinCubic.actual_oscillatory_kernel_summable (c : O) (hc : c ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    Summable (fun z : O =>
      (eisTraceModChar ShortDraftTrace.breveE
        ConcreteBreveE.breveE_period_coordinates c hc)
          (Ideal.Quotient.mk (Ideal.span {c}) z ^ 2) *
      Complex.exp (-(Real.pi : ℂ) * (η : ℂ) *
        (‖eisEmbedding z‖ ^ 2 : ℂ))) := by sorry
