-- Prove2me | Theorems.hex_8c.hex_5d.Thm_GlobalTheory_HopfPoints_finite_points_separate_rank
-- name    : GlobalTheory.HopfPoints.finite_points_separate_rank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:20:24.959056+00:00
-- url     : https://prove2.me/theorems/8c5dc8e0-9e82-5671-9395-e50d35b71b84
-- title:
--   Hopf Points: finite points separate rank
-- statement:
--   The Hopf Points construction uses the finite points separate rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteHopfPointsSeparate.lean#L15-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteHopfPointsSeparate.lean#L15-L43

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_06.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteHopfPointsSeparate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HopfPoints

theorem GlobalTheory.HopfPoints.finite_points_separate_rank : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (A : Type) [CommRing A] [HopfAlgebra R A] [IsCocomm R A] [Module.Finite R A] [Module.Projective R A], Finite (A →ₐ[R] K) ∧ (∀ a : A, (∀ ψ : A →ₐ[R] K, ψ a = 0) → a = 0) ∧ ∀ q : PrimeSpectrum R, Module.rankAtStalk (R := R) A q = Nat.card (A →ₐ[R] K) := by sorry
