-- Prove2me | Theorems.hex_71.hex_dc.Thm_GlobalTheory_CompanionTheory_ToricBasis_quad_nonneg
-- name    : GlobalTheory.CompanionTheory.ToricBasis.quad_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:23:30.612977+00:00
-- url     : https://prove2.me/theorems/71dc899f-0fcd-4821-b664-9d7e4d18ae6e
-- title:
--   Toric Basis: quad nonneg
-- statement:
--   The Toric Basis construction uses the quad nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsAdaptedUnimodular.lean#L81-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsAdaptedUnimodular.lean#L81-L85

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

theorem GlobalTheory.CompanionTheory.ToricBasis.quad_nonneg {g : ℕ} {A : Matrix (Fin g) (Fin g) ℤ}
    (hA : (A.map (fun x : ℤ => (x : ℝ))).PosSemidef) (v : Fin g → ℤ) : 0 ≤ v ⬝ᵥ A *ᵥ v := by sorry
