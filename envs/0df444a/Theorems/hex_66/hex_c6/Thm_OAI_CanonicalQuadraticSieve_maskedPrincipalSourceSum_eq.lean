-- Prove2me | Theorems.hex_66.hex_c6.Thm_OAI_CanonicalQuadraticSieve_maskedPrincipalSourceSum_eq
-- name    : OAI.CanonicalQuadraticSieve.maskedPrincipalSourceSum_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-08T00:45:05.405252+00:00
-- url     : https://prove2.me/theorems/66c6bfc1-7f5e-4c7d-b2ad-913ee0d0a9fd
-- title:
--   Canonical Quadratic Sieve: masked Principal Source Sum eq
-- statement:
--   The Canonical Quadratic Sieve construction uses the masked Principal Source Sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/CubicSieve/PrincipalDensity.lean#L208-L230
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/CubicSieve/PrincipalDensity.lean#L208-L230

import Definitions.hex_9a.hex_8e.Def_OAI_NumberTheory_DirichletL_QuadraticSieve_RetainedDualBounds
import Definitions.hex_27.hex_14.Def_OAI_NumberTheory_DirichletL_CubicSieve_PrincipalDensity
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
open scoped BigOperators
open scoped BigOperators Classical SchwartzMap
open OAI.CanonicalQuadraticSieve
open ActualEisensteinCubic ConcreteTraceCRT ConcretePrimeRowBridge EisensteinSchwartzPoisson
open TruncatedPrincipalPoisson IdealMobiusDivisorSum
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
omit [DecidableEq m] [DecidableEq n]

theorem OAI.CanonicalQuadraticSieve.maskedPrincipalSourceSum_eq (G : Ideal O) (hG : Squarefree G)
    (W : 𝓢(ℝ,ℂ)) (hW : W 0=0) (rows : m → Ideal O) (cols : n → Ideal O)
    (a : n → ℂ) (M T : ℝ)
    (hcols : ∀ j, Admissible (cols j)) (hGc : ∀ j, IsCoprime G (cols j)) :
    maskedPrincipalSourceSum G W rows cols a M =
      paperRadialFourier W 0*maskedSourceDensity G rows cols a M -
      paperRadialFourier W 0*maskedPrincipalDivisorCorrection G rows cols cols a a M
        (fun i => T*sourcePrincipalScale M (rows i)) +
      originalMaskedTruncatedMiddle G W rows cols cols a a M
        (fun i => sourcePrincipalScale M (rows i)/T)
        (fun i => T*sourcePrincipalScale M (rows i)) (T^4) +
      maskedSourceErrorSum G W rows cols a M T := by sorry
