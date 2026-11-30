-- Prove2me | Theorems.hex_8e.hex_23.Thm_GlobalTheory_T_homog_relation_ratio_reindex
-- name    : GlobalTheory.T.homog_relation_ratio_reindex
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:24:13.233076+00:00
-- url     : https://prove2.me/theorems/8e23627c-edd1-564d-b857-cc7a144ab577
-- title:
--   T: homog relation ratio reindex
-- statement:
--   The T construction uses the homog relation ratio reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HomogRelationRatioReindexStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HomogRelationRatioReindexStatement.lean#L7-L8

import Mathlib
import Definitions.hex_54.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HomogRelationRatioReindex
import Mathlib
import Definitions.hex_5d.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSmoothHermTrivLine
import Definitions.hex_83.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HomogRelationRatioReindexStatement
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.homog_relation_ratio_reindex : ∀ (K₀ K : Type) [Fintype K₀] [Fintype K] (J₀ : K₀ → Type) (J : K → Type) [∀ k, Fintype (J₀ k)] [∀ k, Fintype (J k)] (Ω₀ Ω : Type) [Field Ω₀] [Field Ω] (y₀ : (Σ k, J₀ k) → Ω₀) (y : (Σ k, J k) → Ω) (bk : K₀ → K) (bx : ∀ k, J₀ k ≃ J (bk k)) (i : Ω₀ →+* Ω) (q r : Σ k, J k) (n : ℕ) (c : ℕ → MRing J₀) (a : K₀ → ℕ), (∀ k a, y ⟨bk k, bx k a⟩ = i (y₀ ⟨k, a⟩)) → q.1 = r.1 → y r ≠ 0 → (∀ j, IsMultiHomog (c j) a) → (∑ j ∈ Finset.range (n + 1), i (aeval y₀ (c j)) * (y q / y r) ^ j = 0) → ∀ z ∈ mcPts (mCoordIdeal y), z r ≠ 0 → ∀ w : (Σ k, J₀ k) → ℂ, SameOrbit (fun p => z (GlobalTheory.CompanionTheory.Ar.Chg.blkV bk bx p)) w → ∑ j ∈ Finset.range (n + 1), eval w (map (Int.castRingHom ℂ) (c j)) * (z q / z r) ^ j = 0 := by sorry
