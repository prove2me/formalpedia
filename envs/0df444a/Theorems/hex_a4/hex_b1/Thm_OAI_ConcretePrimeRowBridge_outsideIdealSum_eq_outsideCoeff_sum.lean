-- Prove2me | Theorems.hex_a4.hex_b1.Thm_OAI_ConcretePrimeRowBridge_outsideIdealSum_eq_outsideCoeff_sum
-- name    : OAI.ConcretePrimeRowBridge.outsideIdealSum_eq_outsideCoeff_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T07:18:42.382072+00:00
-- url     : https://prove2.me/theorems/a4b1c321-53d9-43a3-aa81-f6776ddb31e5
-- title:
--   Concrete Prime Row Bridge: outside Ideal Sum eq outside Coeff sum
-- statement:
--   The Concrete Prime Row Bridge construction uses the outside Ideal Sum eq outside Coeff sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/PrimeRows/NormFiberExtraction.lean#L494-L519
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/PrimeRows/NormFiberExtraction.lean#L494-L519

import Definitions.hex_cb.hex_15.Def_OAI_NumberTheory_DirichletL_Hecke_PrimeExtraction
import Definitions.hex_5c.hex_da.Def_OAI_NumberTheory_DirichletL_PrimeRows_NormFiberExtraction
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
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open MulChar AddChar
open Filter Asymptotics
open scoped LSeries.notation ArithmeticFunction.Moebius
open Filter
open MulChar AddChar
open MulChar AddChar
open scoped LSeries.notation ArithmeticFunction.Moebius
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Filter Asymptotics
open Filter Asymptotics MeasureTheory
open scoped Topology
open OAI.ConcretePrimeRowBridge
open ShortDraftHeckeBridge FiniteSFactor

theorem OAI.ConcretePrimeRowBridge.outsideIdealSum_eq_outsideCoeff_sum
    (S : Finset (Ideal O)) (D : ℕ)
    (w : Ideal O → ℂ) (W : ℕ → ℂ) :
    (∑ I ∈ outsideIdealsUpTo S D,
      w I * W (Ideal.absNorm I)) =
      ∑ n ∈ Finset.Icc 1 D,
        FiniteSFactor.outsideCoeff S w n * W n := by sorry
