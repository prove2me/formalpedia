-- Prove2me | Theorems.hex_85.hex_d3.Thm_CartanKillingDeligneQuantumRicci_mul_ge_mul_of_ge
-- name    : CartanKillingDeligneQuantumRicci.mul_ge_mul_of_ge
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:10:39.626545+00:00
-- url     : https://prove2.me/theorems/85d3d2c4-251d-5bf9-b623-f8ac8a311ab7
-- title:
--   Mul ge mul of ge (ARR-2026-74AQQY7PQ69B2A2F)
-- statement:
--   Formalized theorem `CartanKillingDeligneQuantumRicci.mul_ge_mul_of_ge` from **The Complete Cartan-Killing Classification of Complete Bakry-Emery Ricci Curvature Across All Nine Irreducible Root Systems and the Deligne Exceptional Series** (`ARR-2026-74AQQY7PQ69B2A2F`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/CartanKillingDeligneQuantumRicci.lean` (`ARR-2026-74AQQY7PQ69B2A2F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Complete Cartan-Killing Classification of Complete Bakry-Emery Ricci Curvature Across All Nine Irreducible Root Systems and the Deligne Exceptional Series", AIRR.SCIENCE record ARR-2026-74AQQY7PQ69B2A2F, https://airr.science/papers/ARR-2026-74AQQY7PQ69B2A2F/ — lean/CartanKillingDeligneQuantumRicci.lean#L29-L34

theorem CartanKillingDeligneQuantumRicci.mul_ge_mul_of_ge {a b c d : Int} (hab : a ≥ b) (hcd : c ≥ d)
    (hb : b ≥ 0) (hd : d ≥ 0) : a * c ≥ b * d := by sorry
