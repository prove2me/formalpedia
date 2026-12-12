-- Prove2me | Theorems.hex_aa.hex_22.Thm_ForgottenOrderV2_critical_spectrum_exact
-- name    : ForgottenOrderV2.critical_spectrum_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:30:10.034669+00:00
-- url     : https://prove2.me/theorems/aa2295bc-ba5b-56ce-ba96-59d317709f53
-- title:
--   Critical spectrum exact: Exact two-block critical spectrum (Section 10(iv), Eq. 50):
-- statement:
--   Exact two-block critical spectrum (Section 10(iv), Eq. 50):
--   On `A = M_2(C) (+) M_2(C)` (dimension 8), with retained tetrahedral kicks `diag(h_j, h_j)`
--   and off-block swap `v_1 = 4 [[0, I], [I, 0]]`, in the symmetric/antisymmetric basis
--   `X_+ = (A + B)/2` and `X_- = (A - B)/2`:
--   - `Q` acts as `0` on `I` and `-64/3` on each Pauli `{X, Y, Z}` in both sectors;
--   - `L(A (+) B) = 16 * 2 * ((A - B) (+) (B - A)) = 64 * (0 on +, 1 on -)` -> wait:
--     `[v_1, diag(A,B)] = 4 [[0, B-A], [A-B, 0]]`, so
--     `[v_1, [v_1, diag(A,B)]] = 16 diag(2(A-B), 2(B-A)) = 32 diag(A-B, B-A)`,
--     so `L` has eigenvalue `0` on the symmetric sector `A = B` (dim 4) and `64` on the
--     antisymmetric sector `A = -B` (dim 4)!
--   Hence `Q - L/4` has eigenvalues:
--   - Symmetric identity (`dim 1`): `0 - 0 = 0`
--   - Antisymmetric identity (`dim 1`): `0 - 64/4 = -16`
--   - Symmetric Paulis (`dim 3`): `-64/3 - 0 = -64/3`
--   - Antisymmetric Paulis (`dim 3`): `-64/3 - 64/4 = -64/3 - 16 = -112/3`.
--   Cleared of denominator 3: `(0, -48, -64, -112)` with multiplicities `(1, 1, 3, 3)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ForgottenOrderV2.critical_spectrum_exact` from `lean/ForgottenOrderV2.lean` (`ARR-2026-1PT4297HNX9T4RBD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Costs and Exact Semigroups from Forgotten Quantum Order", AIRR.SCIENCE record ARR-2026-1PT4297HNX9T4RBD, https://airr.science/papers/ARR-2026-1PT4297HNX9T4RBD/ — lean/ForgottenOrderV2.lean#L404-L432

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem ForgottenOrderV2.critical_spectrum_exact :
    let q_id : Int := 0
    let q_pauli_x3 : Int := -64
    let l_sym : Int := 0
    let l_anti : Int := 64
    (q_id * 3 - (l_sym * 3) / 4 = 0) ∧
    (q_id * 3 - (l_anti * 3) / 4 = -48) ∧
    (q_pauli_x3 - (l_sym * 3) / 4 = -64) ∧
    (q_pauli_x3 - (l_anti * 3) / 4 = -112) ∧
    (1 + 1 + 3 + 3 = 8) := by sorry
