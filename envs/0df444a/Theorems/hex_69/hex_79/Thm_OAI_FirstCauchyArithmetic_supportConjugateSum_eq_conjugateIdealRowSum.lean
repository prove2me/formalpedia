-- Prove2me | Theorems.hex_69.hex_79.Thm_OAI_FirstCauchyArithmetic_supportConjugateSum_eq_conjugateIdealRowSum
-- name    : OAI.FirstCauchyArithmetic.supportConjugateSum_eq_conjugateIdealRowSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T09:23:10.250212+00:00
-- url     : https://prove2.me/theorems/69793dcd-83a9-4682-8df1-bf378b3b2f73
-- title:
--   First Cauchy Arithmetic: support Conjugate Sum eq conjugate Ideal Row Sum
-- statement:
--   The First Cauchy Arithmetic construction uses the support Conjugate Sum eq conjugate Ideal Row Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/RayCharacters.lean#L669-L689
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/GaussSum/RayCharacters.lean#L669-L689

import Definitions.hex_91.hex_31.Def_OAI_NumberTheory_DirichletL_GaussSum_CompletedExpansion
import Definitions.hex_b0.hex_30.Def_OAI_NumberTheory_DirichletL_GaussSum_RayCharacters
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
open Filter Asymptotics Ideal NumberField
open Filter
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped ContDiff FourierTransform SchwartzMap
open scoped BigOperators Classical
open scoped BigOperators Classical
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open MeasureTheory Set
open scoped BigOperators
open scoped BigOperators Classical
open scoped BigOperators Classical
open ActualEisensteinCubic UniqueFactorizationMonoid
open scoped BigOperators Classical
open OAI.FirstCauchyArithmetic
open ActualEisensteinCubic ConcretePrimeRowBridge

theorem OAI.FirstCauchyArithmetic.supportConjugateSum_eq_conjugateIdealRowSum
    {ι : Type*} [DecidableEq ι] (P : ι → Ideal O) [∀ i, (P i).IsMaximal]
    (hinj : Function.Injective P) (hg : ∀ i, lambda ∉ P i)
    (B : Finset ι) (C : Finset ι → ℂ) (h : O) :
    supportConjugateSum P hg B C h =
      conjugateIdealRowSum (supportIdealFamily P B) (supportIdealFamily_pos P B)
        (supportIdealFamily_good P hg B) (fun I => C (recoveredSupport P B I)) h := by sorry
