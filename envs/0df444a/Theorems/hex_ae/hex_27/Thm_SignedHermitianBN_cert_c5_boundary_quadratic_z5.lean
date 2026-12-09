-- Prove2me | Theorems.hex_ae.hex_27.Thm_SignedHermitianBN_cert_c5_boundary_quadratic_z5
-- name    : SignedHermitianBN.cert_c5_boundary_quadratic_z5
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T13:33:03.845124+00:00
-- url     : https://prove2.me/theorems/ae27c548-61c6-5160-936a-8d3484b74eb9
-- title:
--   Cert c5 boundary quadratic z5: Theorem 5 (Exact Z[sqrt(5)] Endpoint Verification for the C_5 Boundary Quadratic `Q_0(t)`):
-- statement:
--   Theorem 5 (Exact Z[sqrt(5)] Endpoint Verification for the C_5 Boundary Quadratic `Q_0(t)`):
--   In `Z[sqrt(5)]`, `A = sqrt(5) - 2 = ⟨-2, 1⟩`, `2*t0 = 3 - sqrt(5) = ⟨3, -1⟩`:
--     - `Q_0(A) = A^2 - 2*(sqrt(5)-1)*A + (16 - 7*sqrt(5)) = 11 - 5*sqrt(5) = ⟨11, -5⟩ < 0` (since `11^2 = 121 < 125 = 5*5^2`).
--     - `4 * Q_0(t0) = (2*t0)^2 - 4*(sqrt(5)-1)*(2*t0) + 4*(16 - 7*sqrt(5)) = 110 - 50*sqrt(5) = 10*(11 - 5*sqrt(5)) < 0`.
--   Zero-axiom decidable ring certificate!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedHermitianBN.cert_c5_boundary_quadratic_z5` from `src/lean/SignedHermitianBollobasNikiforovCore.lean` (`ARR-2026-1V2P3PP1HC81JB98`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Signed, Hermitian, and Negative-Eigenvalue Bollobas-Nikiforov Laws: Odd-Antihole Breakdown, Perfect-Graph Collapse, and Exact C_5 Quintic Optimality", AIRR.SCIENCE record ARR-2026-1V2P3PP1HC81JB98, https://airr.science/papers/ARR-2026-1V2P3PP1HC81JB98/ (DOI: 10.5281/zenodo.24731506) â€” src/lean/SignedHermitianBollobasNikiforovCore.lean#L250-L265

import Definitions.hex_f0.hex_85.Def_SignedHermitianBollobasNikiforovCore_81JB98

open SignedHermitianBN SignedHermitianBN.Z5

theorem SignedHermitianBN.cert_c5_boundary_quadratic_z5 :
    let A : Z5 := ⟨-2, 1⟩
    let two_t0 : Z5 := ⟨3, -1⟩
    let s5m1 : Z5 := ⟨-1, 1⟩
    let c0 : Z5 := ⟨16, -7⟩
    (A * A - Z5.scale 2 (s5m1 * A) + c0 = ⟨11, -5⟩) ∧
    (two_t0 * two_t0 - Z5.scale 4 (s5m1 * two_t0) + Z5.scale 4 c0 = ⟨110, -50⟩) ∧
    ((11 : Int) * 11 < 5 * 5 * 5) := by sorry
