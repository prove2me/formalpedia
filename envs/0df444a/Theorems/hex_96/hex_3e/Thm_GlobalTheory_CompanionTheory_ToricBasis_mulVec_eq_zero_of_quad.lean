-- Prove2me | Theorems.hex_96.hex_3e.Thm_GlobalTheory_CompanionTheory_ToricBasis_mulVec_eq_zero_of_quad
-- name    : GlobalTheory.CompanionTheory.ToricBasis.mulVec_eq_zero_of_quad
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:17:01.922394+00:00
-- url     : https://prove2.me/theorems/963e17fa-6e9b-4246-8b6b-298684f0b762
-- title:
--   Toric Basis: mul Vec eq zero of quad
-- statement:
--   The Toric Basis construction uses the mul Vec eq zero of quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsAdaptedUnimodular.lean#L87-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsAdaptedUnimodular.lean#L87-L97

import Mathlib
import Definitions.hex_45.hex_85.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAdaptedUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ToricBasis

theorem GlobalTheory.CompanionTheory.ToricBasis.mulVec_eq_zero_of_quad {g : ℕ} {A : Matrix (Fin g) (Fin g) ℤ}
    (hA : (A.map (fun x : ℤ => (x : ℝ))).PosSemidef) (v : Fin g → ℤ) (h : v ⬝ᵥ A *ᵥ v = 0) :
    A *ᵥ v = 0 := by sorry
