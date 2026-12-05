-- Prove2me | Theorems.hex_bb.hex_ba.Thm_WeilConjectures_ArtinApprox_T_K_prime_of_T_K
-- name    : WeilConjectures.ArtinApprox.T_K_prime_of_T_K
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:51:50.923437+00:00
-- url     : https://prove2.me/theorems/bbba5d1e-d797-54cd-bfa0-4822436cf9e0
-- title:
--   Approximation for solutions with zero constant term implies the general case
-- statement:
--   For a field $K$ and $n\in\mathbb N$, the core approximation property `T_K K n` (solutions with zero constant term) implies `T_K' K n` (arbitrary solutions), by translating the solution by its constant term.
-- source:
--   Auxiliary lemma of this formalization (Artin approximation, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_98.hex_46.Def_WeilConjectures_ArtinApprox_ApproximationProperty

open WeilConjectures
open WeilConjectures.ArtinApprox
open IsLocalRing MvPolynomial
universe u v
variable (K : Type u) [Field K]
variable {K}

theorem WeilConjectures.ArtinApprox.T_K_prime_of_T_K {n : ℕ} (h : T_K K n) : T_K' K n := by sorry
