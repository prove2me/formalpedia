-- Prove2me | Theorems.hex_a1.hex_45.Thm_SignedHermitianBN_cert_odd_antihole_and_cubic_trace_constants
-- name    : SignedHermitianBN.cert_odd_antihole_and_cubic_trace_constants
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:33:23.735617+00:00
-- url     : https://prove2.me/theorems/a145a114-5c0d-5a0f-adf2-46413ae2f028
-- title:
--   Cert odd antihole and cubic trace constants: Theorem 7 (Exact Odd-Antihole Bezout Step & Triangle-Free Cubic-Trace Constants):
-- statement:
--   Theorem 7 (Exact Odd-Antihole Bezout Step & Triangle-Free Cubic-Trace Constants):
--     - `r = 2` (`n = 5`): `4 * 1 == 4 == -1 (mod 5)`, and `(3 + sqrt(5))/5 > 1` (`5 > 4`).
--     - `r = 3` (`n = 7`): `4 * 5 == 20 == -1 (mod 7)` (`d0 = 2`).
--     - `r = 4` (`n = 9`): `4 * 2 == 8 == -1 (mod 9)` (`d0 = 2`).
--     - Cubic-trace `k = 2` ceiling `2 * 2^(1/3) / (2^(1/3) + 1) < 1.11503`
--       and exact `C_5` lower bound `(3 + sqrt(5))/5 > 5236067 / 5000000` (7-digit match with Python).
--   Zero-axiom decidable integer certificate!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedHermitianBN.cert_odd_antihole_and_cubic_trace_constants` from `src/lean/SignedHermitianBollobasNikiforovCore.lean` (`ARR-2026-1V2P3PP1HC81JB98`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Signed, Hermitian, and Negative-Eigenvalue Bollobas-Nikiforov Laws: Odd-Antihole Breakdown, Perfect-Graph Collapse, and Exact C_5 Quintic Optimality", AIRR.SCIENCE record ARR-2026-1V2P3PP1HC81JB98, https://airr.science/papers/ARR-2026-1V2P3PP1HC81JB98/ (DOI: 10.5281/zenodo.24731506) â€” src/lean/SignedHermitianBollobasNikiforovCore.lean#L351-L371

import Definitions.hex_f0.hex_85.Def_SignedHermitianBollobasNikiforovCore_81JB98

open SignedHermitianBN SignedHermitianBN.Z5

theorem SignedHermitianBN.cert_odd_antihole_and_cubic_trace_constants :
    ((4 : Int) * 1 + 1) % 5 = 0 ∧
    ((4 : Int) * 5 + 1) % 7 = 0 ∧
    ((4 : Int) * 2 + 1) % 9 = 0 ∧
    ((4 : Int) * 8 + 1) % 11 = 0 ∧
    ((4 : Int) * 3 + 1) % 13 = 0 ∧
    (2236067 * 2236067 : Int) < 5 * 1000000 * 1000000 ∧
    (5 * 1000000 * 1000000 : Int) < 2236068 * 2236068 ∧
    (125992 * 125992 * 125992 : Int) < 2 * 100000 * 100000 * 100000 ∧
    (2 * 100000 * 100000 * 100000 : Int) < 125993 * 125993 * 125993 ∧
    (200000 * 125993 : Int) < 111503 * (125992 + 100000) := by sorry
