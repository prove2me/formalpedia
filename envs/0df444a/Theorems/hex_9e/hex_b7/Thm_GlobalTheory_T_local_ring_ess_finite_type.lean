-- Prove2me | Theorems.hex_9e.hex_b7.Thm_GlobalTheory_T_local_ring_ess_finite_type
-- name    : GlobalTheory.T.local_ring_ess_finite_type
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:14:23.250164+00:00
-- url     : https://prove2.me/theorems/9eb70ca8-fb71-56a0-a3dc-a151f4ae5e5d
-- title:
--   T: local ring ess finite type
-- statement:
--   The T construction uses the local ring ess finite type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalRingEssFiniteTypeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalRingEssFiniteTypeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c3.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingEssFiniteType
import Mathlib
import Definitions.hex_72.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeIsMaximalOfIsFractionRing
import Definitions.hex_ba.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingEssFiniteTypeStatement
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

theorem GlobalTheory.T.local_ring_ess_finite_type : ∀ (B : Type) [Fintype B] (J : B → Type) [∀ k, Fintype (J k)] (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (w : (Σ k, J k) → K) (W : Ideal (MRing J)) (c : ∀ k, J k), (mCoordIdeal w).IsPrime → W.IsPrime → mCoordIdeal w ≤ W → (∀ k, (X ⟨k, c k⟩ : MRing J) ∉ W) → ∀ [Algebra (ZMod p) (locRing (mCoordIdeal w) W)], Algebra.EssFiniteType (ZMod p) (locRing (mCoordIdeal w) W) := by sorry
