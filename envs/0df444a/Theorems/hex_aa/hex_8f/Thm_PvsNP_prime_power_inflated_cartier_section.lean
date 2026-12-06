-- Prove2me | Theorems.hex_aa.hex_8f.Thm_PvsNP_prime_power_inflated_cartier_section
-- name    : PvsNP.prime_power_inflated_cartier_section
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T20:48:41.786053+00:00
-- url     : https://prove2.me/theorems/aa8fef9e-8339-5cca-ae94-67ad02364daa
-- title:
--   A Cartier section preserves the inflated prime-power denominator
-- statement:
--   Over residues modulo p^(k+1), let Q be a unit formal power series. After using the denominator Q^(p^k), a base-p multivariate Cartier section of a rational series only changes its numerator. The same denominator is retained exactly.
-- source:
--   Exact native-clock summaries and bounded algebraic response

import Mathlib

set_option autoImplicit false

theorem PvsNP.prime_power_inflated_cartier_section {σ : Type} {p : ℕ} [Fact p.Prime] (k : ℕ) (hp : p ≠ 0)
    (d : σ →₀ ℕ) (digits : ∀ i, d i < p)
    (P Q Inv : MvPowerSeries σ (ZMod (p ^ (k + 1)))) (inverse : Q * Inv = 1) :
    let sectionAt : MvPowerSeries σ (ZMod (p ^ (k + 1))) →
        MvPowerSeries σ (ZMod (p ^ (k + 1))) :=
      fun S n => MvPowerSeries.coeff (p • n + d) S
    sectionAt (P * Inv ^ (p ^ k)) =
      sectionAt (P * (Q ^ (p ^ k)) ^ (p - 1)) * Inv ^ (p ^ k) := by sorry
