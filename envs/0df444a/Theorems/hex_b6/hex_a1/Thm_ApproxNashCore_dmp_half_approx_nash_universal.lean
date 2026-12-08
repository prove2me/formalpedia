-- Prove2me | Theorems.hex_b6.hex_a1.Thm_ApproxNashCore_dmp_half_approx_nash_universal
-- name    : ApproxNashCore.dmp_half_approx_nash_universal
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:06:17.592902+00:00
-- url     : https://prove2.me/theorems/b6a12b6c-7c78-5c82-a2f3-f002f274c13e
-- title:
--   Dmp half approx nash universal: Theorem 3 (Universal Exact 1/2-Approximate Nash Equilibrium in Any [0, P]-Bimatrix Game):
-- statement:
--   Theorem 3 (Universal Exact 1/2-Approximate Nash Equilibrium in Any [0, P]-Bimatrix Game):
--       Let (A, B) be ANY m x n bimatrix game with payoffs in [0, P] (P >= 0).
--       Pick ANY row i0, let j* be a column best response to i0 (B i0 j <= B i0 j* for all j),
--       and let i* be a row best response to j* (A i j* <= A i* j* for all i).
--       Consider the profile x = (1/2) e_{i0} + (1/2) e_{i*}, y = e_{j*}.
--       Then universally (without floating point, cleared by factor 2):
--         (a) Row player's regret against y = e_{j*} is at most P/2:
--               2 * A i j* - (A i0 j* + A i* j*) <= P   for ALL i : Fin m;
--         (b) Column player's regret against x = (e_{i0} + e_{i*})/2 is at most P/2:
--               (B i0 j + B i* j) - (B i0 j* + B i* j*) <= P   for ALL j : Fin n!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApproxNashCore.dmp_half_approx_nash_universal` from `lean/ApproxNashCore.lean` (`ARR-2026-5N6JS427YN8X7R1F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Formalization and Exact-Rational Certificates for Polynomial-Time 1/5-Approximate Nash Equilibria", AIRR.SCIENCE record ARR-2026-5N6JS427YN8X7R1F, https://airr.science/papers/ARR-2026-5N6JS427YN8X7R1F/ (DOI: 10.5281/zenodo.24645669) â€” lean/ApproxNashCore.lean#L84-L113

import Definitions.hex_2b.hex_6d.Def_ApproxNashCore_8X7R1F

open ApproxNashCore

theorem ApproxNashCore.dmp_half_approx_nash_universal {m n : Nat}
    (A B : Fin m → Fin n → Int) (P : Int)
    (i0 istar : Fin m) (jstar : Fin n)
    (hA0 : ∀ i j, 0 ≤ A i j) (hAP : ∀ i j, A i j ≤ P)
    (hB0 : ∀ i j, 0 ≤ B i j) (hBP : ∀ i j, B i j ≤ P)
    (hj_br : ∀ j : Fin n, B i0 j ≤ B i0 jstar)
    (hi_br : ∀ i : Fin m, A i jstar ≤ A istar jstar) :
    (∀ i : Fin m, 2 * A i jstar - (A i0 jstar + A istar jstar) ≤ P) ∧
    (∀ j : Fin n, (B i0 j + B istar j) - (B i0 jstar + B istar jstar) ≤ P) := by sorry
