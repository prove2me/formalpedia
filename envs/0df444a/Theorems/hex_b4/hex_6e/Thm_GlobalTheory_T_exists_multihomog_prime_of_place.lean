-- Prove2me | Theorems.hex_b4.hex_6e.Thm_GlobalTheory_T_exists_multihomog_prime_of_place
-- name    : GlobalTheory.T.exists_multihomog_prime_of_place
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:03:09.333481+00:00
-- url     : https://prove2.me/theorems/b46e4897-ddcc-5621-a1ef-67c43073949e
-- title:
--   T: exists multihomog prime of place
-- statement:
--   The T construction uses the exists multihomog prime of place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsMultihomogPrimeOfPlaceStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsMultihomogPrimeOfPlaceStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsMultihomogPrimeOfPlace
import Mathlib
import Definitions.hex_72.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeIsMaximalOfIsFractionRing
import Definitions.hex_33.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsMultihomogPrimeOfPlaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.FunctionField GroundTheory.Heights₂.Heights.Inter IsLocalRing GlobalTheory.CompanionTheory.Ar.GeoDeg
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_multihomog_prime_of_place : ∀ (B : Type) [Fintype B] (J : B → Type) [∀ k, Fintype (J k)] (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K] [IsFunctionField (ZMod p) K] (w : (Σ k, J k) → K) (v : Place (ZMod p) K) (c : ∀ k, J k), (∀ k, w ⟨k, c k⟩ ≠ 0) → (∀ k i, v.valuation (w ⟨k, i⟩) ≤ v.valuation (w ⟨k, c k⟩)) → ∃ W : Ideal (MRing J), W.IsPrime ∧ IsMultiHomogIdeal W ∧ mCoordIdeal w ≤ W ∧ (∀ k, (X ⟨k, c k⟩ : MRing J) ∉ W) ∧ Dom v w W ∧ ∀ (e : B → ℕ) (g : MRing J), IsMultiHomog g e → (g ∈ W ↔ v.valuation (aeval w g) < ∏ k, v.valuation (w ⟨k, c k⟩) ^ e k) := by sorry
