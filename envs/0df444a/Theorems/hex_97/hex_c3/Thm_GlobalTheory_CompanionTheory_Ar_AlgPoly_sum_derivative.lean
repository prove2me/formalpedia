-- Prove2me | Theorems.hex_97.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_sum_derivative
-- name    : GlobalTheory.CompanionTheory.Ar.AlgPoly.sum_derivative
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:30:40.159847+00:00
-- url     : https://prove2.me/theorems/97c3d5f3-2e58-5c86-b97d-a0b100af64ef
-- title:
--   Alg Poly: sum derivative
-- statement:
--   The Alg Poly construction uses the sum derivative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AlgebraicElementHomogRelation.lean#L133-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AlgebraicElementHomogRelation.lean#L133-L136

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicElementHomogRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AlgPoly
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.AlgPoly.sum_derivative (q : Polynomial ℂ) (n : ℕ) (hn : q.natDegree ≤ n) (τ : ℂ) :
    ∑ j ∈ Finset.range (n + 1), (j : ℂ) * q.coeff j * τ ^ (j - 1) = (Polynomial.derivative q).eval τ := by sorry
