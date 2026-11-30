-- Prove2me | Theorems.hex_49.hex_5b.Thm_GlobalTheory_exists_separable_normalisation_reduced_fibres
-- name    : GlobalTheory.exists_separable_normalisation_reduced_fibres
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:32:30.665839+00:00
-- url     : https://prove2.me/theorems/495ba762-77d5-4547-881f-96fb683fa424
-- title:
--   Global Theory: exists separable normalisation reduced fibres
-- statement:
--   The Global Theory construction uses the exists separable normalisation reduced fibres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparableNormalisationReducedFibres.lean#L146-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeparableNormalisationReducedFibres.lean#L146-L163

import Mathlib
import Definitions.hex_07.hex_f5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_KaehlerPlace
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_cb.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedFibresAlmostAllOfSeparableDedekindCurveStatement
import Definitions.hex_cb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NoetherNormalizationFiniteAevalPowAddStatement
import Definitions.hex_e9.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparableNormalisationReducedFibres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
open GroundTheory.FunctionField GroundTheory.Arith.SchemeCoh KaehlerDifferential

theorem GlobalTheory.exists_separable_normalisation_reduced_fibres : ∀ (k A : Type) [Field k] [IsAlgClosed k] [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra.FiniteType k A], ¬ IsField A → ∃ y : A, (Polynomial.aeval (R := k) y).Finite ∧ ∃ δ : k[X], δ ≠ 0 ∧ ∀ α : k, δ.eval α ≠ 0 → ∀ Q : Ideal A, Q.IsMaximal → y - algebraMap k A α ∉ Q ^ 2 := by sorry
