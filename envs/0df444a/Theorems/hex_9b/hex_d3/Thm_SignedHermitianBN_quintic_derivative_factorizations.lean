-- Prove2me | Theorems.hex_9b.hex_d3.Thm_SignedHermitianBN_quintic_derivative_factorizations
-- name    : SignedHermitianBN.quintic_derivative_factorizations
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:32:57.758184+00:00
-- url     : https://prove2.me/theorems/9bd3bd90-9606-5b1d-8736-b50bdc8b281f
-- title:
--   Quintic derivative factorizations: Theorem 4 (Exact Sign-Definite Partial Derivative Factorizations for `T = l1^2 + l2^2`):
-- statement:
--   Theorem 4 (Exact Sign-Definite Partial Derivative Factorizations for `T = l1^2 + l2^2`):
--   Substituting `c = p * s * (T - 5)` (with `T = s^2 - 2*p`) into the numerators of
--   `dT/dc` and `dT/dm2` yields the exact algebraic factorizations:
--     (i) `4 * p * (T - p) - 10 * p - T * (T - 5) = (T - 2 * p) * (5 - (T - 2 * p))`,
--     (ii) `4 * p * p - (T + 2 * p) * (T - p) = (2 * p - T) * (3 * p + T)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedHermitianBN.quintic_derivative_factorizations` from `src/lean/SignedHermitianBollobasNikiforovCore.lean` (`ARR-2026-1V2P3PP1HC81JB98`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Signed, Hermitian, and Negative-Eigenvalue Bollobas-Nikiforov Laws: Odd-Antihole Breakdown, Perfect-Graph Collapse, and Exact C_5 Quintic Optimality", AIRR.SCIENCE record ARR-2026-1V2P3PP1HC81JB98, https://airr.science/papers/ARR-2026-1V2P3PP1HC81JB98/ (DOI: 10.5281/zenodo.24731506) â€” src/lean/SignedHermitianBollobasNikiforovCore.lean#L215-L248

import Definitions.hex_f0.hex_85.Def_SignedHermitianBollobasNikiforovCore_81JB98

open SignedHermitianBN SignedHermitianBN.Z5

theorem SignedHermitianBN.quintic_derivative_factorizations (T p : Int) :
    (4 * p * (T - p) - 10 * p - T * (T - 5) = (T - 2 * p) * (5 - (T - 2 * p))) ∧
    (4 * (p * p) - (T + 2 * p) * (T - p) = (2 * p - T) * (3 * p + T)) := by sorry
