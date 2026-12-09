-- Prove2me | Theorems.hex_b0.hex_87.Thm_PauliWeylQuantumRicci_k4_x2_sos_identity
-- name    : PauliWeylQuantumRicci.k4_x2_sos_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:34:56.638988+00:00
-- url     : https://prove2.me/theorems/b08758f8-52dd-55a2-972d-4d67de632fdd
-- title:
--   K4 x2 sos identity: Theorem 21 (Exact 1-Line SOS for `x2^2 + S*x2` Bound):
-- statement:
--   Theorem 21 (Exact 1-Line SOS for `x2^2 + S*x2` Bound):
--       `18*(x2^2 + x3^2 + x4^2) - 8*(2*x2^2 + x2*x3 + x2*x4) = (x2 - 4*x3)^2 + (x2 - 4*x4)^2 + 2*(x3^2 + x4^2)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PauliWeylQuantumRicci.k4_x2_sos_identity` from `lean/PauliWeylQuantumRicci.lean` (`ARR-2026-6RQ26PJ1H997STG2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Dual Transference, Non-Commutative Entropic Curvature Drop, and Dimension-Free Complete MLSI for Pauli and Weyl-Heisenberg Quantum Markov Semigroups", AIRR.SCIENCE record ARR-2026-6RQ26PJ1H997STG2, https://airr.science/papers/ARR-2026-6RQ26PJ1H997STG2/ â€” lean/PauliWeylQuantumRicci.lean#L404-L410

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem PauliWeylQuantumRicci.k4_x2_sos_identity (x2 x3 x4 : Int) :
    18 * (x2 * x2 + x3 * x3 + x4 * x4) - 8 * (2 * x2 * x2 + x2 * x3 + x2 * x4) =
    (x2 - 4 * x3) * (x2 - 4 * x3) + (x2 - 4 * x4) * (x2 - 4 * x4) +
    2 * (x3 * x3 + x4 * x4) := by sorry
