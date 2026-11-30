-- Prove2me | Theorems.hex_c6.hex_53.Thm_OAI_ActualEisensteinCubic_actual_fixed_kernel_eq_dualFixedTerm
-- name    : OAI.ActualEisensteinCubic.actual_fixed_kernel_eq_dualFixedTerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T06:43:41.19009+00:00
-- url     : https://prove2.me/theorems/c65304ca-b5e0-4fc8-a4bb-8926e3f4213e
-- title:
--   Actual Eisenstein Cubic: actual fixed kernel eq dual Fixed Term
-- statement:
--   The Actual Eisenstein Cubic construction uses the actual fixed kernel eq dual Fixed Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/ThetaLocalRows.lean#L31-L74
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/ThetaLocalRows.lean#L31-L74

import Definitions.hex_f0.hex_6e.Def_OAI_NumberTheory_DirichletL_GaussSum_AbelPhaseLimit
import Definitions.hex_10.hex_00.Def_OAI_NumberTheory_DirichletL_GaussSum_ThetaLocalRows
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
open Filter
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open Filter
open scoped Topology
open OAI.ActualEisensteinCubic
open EisensteinEmbedding ConcreteTraceCRT Complex

theorem OAI.ActualEisensteinCubic.actual_fixed_kernel_eq_dualFixedTerm
    (a b k l : ℤ) (η : ℝ) :
    let c : O := ActualEisensteinCoordinates.eval a b
    let y : O := dualFrequencyEquiv (k,l)
    Complex.exp (-(Real.pi : ℂ) *
        (OscSpecial.dualScale η (a : ℝ) (b : ℝ) : ℂ) *
        (‖eisEmbedding y‖ ^ 2 : ℂ)) *
      fixedDualPhase c y =
      OscSpecial.dualFixedTerm η (a : ℝ) (b : ℝ) (k,l) := by sorry
