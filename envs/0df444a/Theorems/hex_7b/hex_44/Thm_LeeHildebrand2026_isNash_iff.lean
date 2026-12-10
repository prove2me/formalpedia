-- Prove2me | Theorems.hex_7b.hex_44.Thm_LeeHildebrand2026_isNash_iff
-- name    : LeeHildebrand2026.isNash_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:23:51.366763+00:00
-- url     : https://prove2.me/theorems/7b4457c4-2998-5773-af27-af90ef2bdadd
-- title:
--   Nash equilibria are characterized by pure deviations
-- statement:
--   A mixed profile (x, y) is a Nash equilibrium if and only if x and y are probability vectors and no pure strategy of either player earns more than the equilibrium payoff against the other's strategy.
-- source:
--   H. Lee and R. Hildebrand, A Note on 'Equilibrium Identification and Selection in Finite Games': Counterexamples to Completeness and a Corrected Termination Certificate, arXiv:2612.13689v1 (2026), Section 2 (standard fact used throughout)

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib

namespace LeeHildebrand2026

open Finset

theorem isNash_iff {m n : ℕ} (A B : Fin m → Fin n → ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    IsNash A B x y ↔ IsMixed x ∧ IsMixed y ∧ (∀ i, rowPay A i y ≤ payoff A x y) ∧
      (∀ j, rowPay (fun j i => B i j) j x ≤ payoff B x y) := by sorry

end LeeHildebrand2026
