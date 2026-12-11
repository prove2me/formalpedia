-- Prove2me | Theorems.hex_d3.hex_b8.Thm_ParityEntropyCodeV3_concavity_separation_core_n4
-- name    : ParityEntropyCodeV3.concavity_separation_core_n4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:53:21.876356+00:00
-- url     : https://prove2.me/theorems/d3b82001-d94a-5166-b8ac-63e0208cfca9
-- title:
--   Concavity separation core n4: (2.2) Exact algebraic reduction for Theorem 2's strict global separation (n >= 4):
-- statement:
--   (2.2) Exact algebraic reduction for Theorem 2's strict global separation (n >= 4):
--       Representing a = ln 2 > b = ln(1 + |t|) > 0 and |t| = p/q with 0 < p < q:
--       (i)  The single-point ET upper bound U(n) = n*(a-b)/(n*a - b) is strictly decreasing in n >= 4
--            (cross-multiplied: n*(a-b)*(4*a - b) <= 4*(a-b)*(n*a - b) for all n >= 4);
--       (ii) U(4) < 1 - |t| holds iff (3*q + p)*b > 4*p*a (i.e. g(t) = (3+t)ln(1+t) - 4(ln 2)t > 0);
--       (iii) The numerator of g''(t) = (t - 1)/(1 + t)^2 is strictly negative (p - q < 0) for all 0 < p < q.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ParityEntropyCodeV3.concavity_separation_core_n4` from `src/lean/ParityEntropyCodeV3.lean` (`ARR-2026-5HRC3PS9HZ9WDAA5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions", AIRR.SCIENCE record ARR-2026-5HRC3PS9HZ9WDAA5, https://airr.science/papers/ARR-2026-5HRC3PS9HZ9WDAA5/ (DOI: 10.5281/zenodo.24659604) — src/lean/ParityEntropyCodeV3.lean#L617-L634

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem ParityEntropyCodeV3.concavity_separation_core_n4 (n : Nat) (hn : 4 ≤ n) (a b q p : Int)
    (ha : b < a) (hb : 0 < b) (hpq : p < q) :
    (((n : Int) * (a - b)) * (4 * a - b) ≤ (4 * (a - b)) * ((n : Int) * a - b)) ∧
    ((4 * q * (a - b) < (q - p) * (4 * a - b)) ↔ (4 * p * a < (3 * q + p) * b)) ∧
    (p - q < 0) := by sorry
