-- Prove2me | Theorems.hex_90.hex_40.Thm_MazurTransfer_Order13ActualNormKernelCyclotomicExactSequence_actual_cyclotomic_exact_sequence_dichotomy
-- name    : MazurTransfer.Order13ActualNormKernelCyclotomicExactSequence.actual_cyclotomic_exact_sequence_dichotomy
-- status  : Proved
-- author  : @Vas
-- created : 2026-10-18T20:53:37.04784+00:00
-- url     : https://prove2.me/theorems/9040a373-4c8c-4d31-ba78-e0813611fb09
-- title:
--   The actual norm kernels satisfy the original cyclotomic short exact sequence dichotomy
-- statement:
--   For every algebraically closed characteristic-zero Galois extension of the rationals and original affine cover, the original actual norm-kernel cyclotomic short exact sequence dichotomy holds. Each branch retains its invariant dimensions, surjective character to the literal nineteen-root representation, injected kernel representation with the exact character-kernel range, and kernel dimension one.
-- source:
--   MazurTheorem Order13ActualNormKernelCyclotomicExactSequence.actual_cyclotomic_exact_sequence_dichotomy; complete original disjunction and telescope retained; Apache-2.0.

import Definitions.hex_3f.hex_0d.Def_MazurTransfer_Order13CyclotomicKernelExactSequenceOriginalDataAndStructuralCertificates20261018
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_f0.hex_e1.Def_MazurTransfer_Order13ActualNormKernelRanksTwoOriginalModuleContextData20261018
/-
Copyright (c) 2026 Vas and contributors. Released under Apache-2.0.
Design boundary: the actual norm factor opposite the actual invariant line
has an equivariant quotient onto the literal cyclotomic19 representation,
with a one-dimensional kernel. Both possible factor orderings are retained.
Named downstream consumer: identifying the remaining arithmetic13 character
and proving the actual local Selmer conditions.
-/
import Definitions.hex_f9.hex_d3.Def_MazurTransfer_Order13ActualNormKernelCyclotomicQuotientOriginalPredicateData20261018
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.RelPicard AlgebraicCurve MazurTransfer
open NeronModelInfra GoodReductionJacobian
open Order13ActualPicardDiamondSchemeEndomorphism Order13ActualPicardNormKernelGaloisAction
open Order13ActualNormKernelCyclotomicCharacter Order13ActualNormKernelCyclotomicQuotient
open Order13ActualNormKernelF19Representation NineteenRootsGaloisRepresentation
open Order13ActualNineteenTorsionNormPairingAdjoint Order13ActualNormKernelProductCardinality
open Order13ActualNormKernelNineteenEmbedding
open scoped CategoryTheory.MonObj
attribute [local instance] kernelCharacterOriginalGroupProvider20261018 kernelCharacterOriginalCommProvider20261018 kernelCharacterOriginalPiHomProvider20261018 kernelCharacterOriginalConjugateHomProvider20261018 kernelCharacterOriginalPrimeProvider20261018 kernelCharacterOriginalLeftModuleProvider20261018 kernelCharacterOriginalRightModuleProvider20261018 kernelCharacterOriginalRootsModuleProvider20261018 kernelNineteenEmbeddingOriginalFiniteProvider20261018

open MazurTorsion.XOneThirteenProjectiveCurve
open Order13ActualNormKernelRanksTwo
open Order13ActualPicardSchemeNineteenNorm
attribute [local instance] originalNormKernelRanksTwoPiFiniteProvider20261018 originalNormKernelRanksTwoConjugateFiniteProvider20261018 originalNormKernelRanksTwoPiExponentProvider20261018 originalNormKernelRanksTwoConjugateExponentProvider20261018 originalNormKernelRanksTwoPiModuleProvider20261018 originalNormKernelRanksTwoConjugateModuleProvider20261018

local instance publicActualCyclotomicExactSequenceFact104Provider20261018 : Fact ((104 : ℚ) ≠ 0) := ⟨by norm_num⟩

open Order13ActualNormKernelCyclotomicExactSequence

theorem MazurTransfer.Order13ActualNormKernelCyclotomicExactSequence.actual_cyclotomic_exact_sequence_dichotomy (K : Type) [Field K] [CharZero K] [IsGalois ℚ K] [IsAlgClosed K]
    (𝒱 : (curveScheme ℚ).TwoAffineOpenCover) :
    (Module.finrank (ZMod 19) (kernelRepresentation K schemePi).invariants = 1 ∧
      HasCyclotomicExactSequence K schemePiConjugate ∧
      Module.finrank (ZMod 19) (kernelRepresentation K schemePiConjugate).invariants = 0) ∨
    (Module.finrank (ZMod 19) (kernelRepresentation K schemePiConjugate).invariants = 1 ∧
      HasCyclotomicExactSequence K schemePi ∧
      Module.finrank (ZMod 19) (kernelRepresentation K schemePi).invariants = 0) := by sorry
