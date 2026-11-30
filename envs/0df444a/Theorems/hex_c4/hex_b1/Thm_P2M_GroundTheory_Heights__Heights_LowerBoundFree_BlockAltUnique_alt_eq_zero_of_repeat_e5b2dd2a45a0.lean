-- Prove2me | Theorems.hex_c4.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_alt_eq_zero_of_repeat_e5b2dd2a45a0
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_alt_eq_zero_of_repeat_e5b2dd2a45a0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:04:32.016882+00:00
-- url     : https://prove2.me/theorems/c4b112b0-c55a-46ca-9463-54270f41c4fa
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique alt eq zero of repeat e5b2dd2a45a0: P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique alt eq zero of repeat e5
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique alt eq zero of repeat e5b2dd2a45a0 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique alt eq zero of repeat e5b2dd2a45a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L206-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L206-L245

import Mathlib
import Definitions.hex_d5.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntProjection
import Definitions.hex_67.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBlockAltUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial Equiv
open GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_alt_eq_zero_of_repeat_e5b2dd2a45a0 (L : RootPoly Ψ N →ₗ[ℚ] ℚ)
    (hL : ∀ w, IsBlockPerm Ψ N j w → ∀ P, L (rename (weylAct Ψ N w) P) = weylSign Ψ N w * L P)
    (b : Ψ × Fin N →₀ ℕ) (τ : Ψ) (i k : Fin N) (hik : ((i : ℕ) < j ↔ (k : ℕ) < j)) (hne : i ≠ k)
    (hb : b (τ, i) = b (τ, k)) : L (monomial b 1) = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«BlockAltUnique».«alt_eq_zero_of_repeat» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_alt_eq_zero_of_repeat_e5b2dd2a45a0
