-- Prove2me | Theorems.hex_db.hex_13.Thm_UpperTheory_padic_span_coordinate_lattice
-- name    : UpperTheory.padic_span_coordinate_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:31:10.597013+00:00
-- url     : https://prove2.me/theorems/db13f506-9d4b-5cd9-888c-dd0d3c7a7919
-- title:
--   Upper Theory: padic span coordinate lattice
-- statement:
--   The Upper Theory construction uses the padic span coordinate lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/PadicSpanCoordinateLattice.lean#L47-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/PadicSpanCoordinateLattice.lean#L47-L87

import Mathlib
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_57.hex_53.Def_Development_AutomorphicArithmetic_DivisorFrames_PadicSpanCoordinateLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad

theorem UpperTheory.padic_span_coordinate_lattice :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (g : ℕ) (j : K →+* ℂ_[p]) (L : Submodule (𝓞 K) (Fin g → K)) (S : Set (Fin g)) (c : Fin g → ℂ_[p]), L.FG → (∀ k, k ∉ S → c k = 0) → (∃ (n : ℕ) (a : Fin n → ℂ_[p]) (v : Fin n → Fin g → K), (∀ m, ‖a m‖ ≤ 1) ∧ (∀ m, v m ∈ L) ∧ c = ∑ m, a m • fun i => j (v m i)) → (∃ (n : ℕ) (a : Fin n → ℂ_[p]) (v : Fin n → Fin g → K), (∀ m, ‖a m‖ ≤ 1) ∧ (∀ m, v m ∈ L ∧ ∀ k, k ∉ S → v m k = 0) ∧ c = ∑ m, a m • fun i => j (v m i)) := by sorry
