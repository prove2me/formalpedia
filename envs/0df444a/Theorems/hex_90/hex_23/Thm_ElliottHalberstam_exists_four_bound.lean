-- Prove2me | Theorems.hex_90.hex_23.Thm_ElliottHalberstam_exists_four_bound
-- name    : ElliottHalberstam.exists_four_bound
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:08:41.40407+00:00
-- url     : https://prove2.me/theorems/90237801-5269-5cda-b980-199142d2ad08
-- title:
--   Estermann's inequality for ζL(χ₁)L(χ₂)L(χ₁χ₂)
-- statement:
--   There is $C > 0$ with the following property. Let $\chi_1, \chi_2, \chi_3$ be non-principal real Dirichlet characters modulo $q_1, q_2, q_3$ with $\chi_3(n) = \chi_1(n)\chi_2(n)$ for all $n$ and $q_3 \le q_1q_2$. If $7/8 \le \beta < 1$ and $L(\beta, \chi_1) = 0$, then
--   $$1 - \beta \le C\,(q_1q_2)^{16(1-\beta)}\,|L(1,\chi_1)|\,|L(1,\chi_2)|\,|L(1,\chi_3)|.$$
--
--   _Role:_ the other case in the proof of Siegel's theorem, using an exceptional zero of $\chi_1$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelTheorem.lean#L89-L162

import Mathlib
import Definitions.hex_7d.hex_d5.Def_EH_SiegelTheorem

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam

theorem ElliottHalberstam.exists_four_bound :
    ∃ C > (0 : ℝ), ∀ (q1 : ℕ) [NeZero q1] (χ1 : DirichletCharacter ℂ q1) (q2 : ℕ) [NeZero q2]
      (χ2 : DirichletCharacter ℂ q2) (q3 : ℕ) [NeZero q3] (χ3 : DirichletCharacter ℂ q3),
      χ1 ≠ 1 → χ1 ^ 2 = 1 → χ2 ≠ 1 → χ2 ^ 2 = 1 → χ3 ≠ 1 → χ3 ^ 2 = 1 →
      (∀ n : ℕ, χ3 n = χ1 n * χ2 n) → (q3 : ℝ) ≤ q1 * q2 →
      ∀ β : ℝ, 7 / 8 ≤ β → β < 1 → LFunction χ1 β = 0 →
      1 - β ≤ C * ((q1 : ℝ) * q2) ^ (16 * (1 - β))
        * (‖LFunction χ1 1‖ * ‖LFunction χ2 1‖ * ‖LFunction χ3 1‖) := by sorry
