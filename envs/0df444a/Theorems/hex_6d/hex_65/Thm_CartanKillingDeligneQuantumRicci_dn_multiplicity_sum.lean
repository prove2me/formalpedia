-- Prove2me | Theorems.hex_6d.hex_65.Thm_CartanKillingDeligneQuantumRicci_dn_multiplicity_sum
-- name    : CartanKillingDeligneQuantumRicci.dn_multiplicity_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:26:00.809644+00:00
-- url     : https://prove2.me/theorems/6d6550b5-6db9-53ea-9b6d-cdd6abab6748
-- title:
--   Dn multiplicity sum: Theorem 5: Exact multiplicity partition for `D_n` (`r = 4(n - 2)`)
-- statement:
--   Theorem 5: Exact multiplicity partition for `D_n` (`r = 4(n - 2)`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingDeligneQuantumRicci.dn_multiplicity_sum` from `lean/CartanKillingDeligneQuantumRicci.lean` (`ARR-2026-74AQQY7PQ69B2A2F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Complete Cartan-Killing Classification of Complete Bakry-Emery Ricci Curvature Across All Nine Irreducible Root Systems and the Deligne Exceptional Series", AIRR.SCIENCE record ARR-2026-74AQQY7PQ69B2A2F, https://airr.science/papers/ARR-2026-74AQQY7PQ69B2A2F/ — lean/CartanKillingDeligneQuantumRicci.lean#L134-L137

theorem CartanKillingDeligneQuantumRicci.dn_multiplicity_sum (n : Int) :
    1 + 1 + (n - 2) + (n - 3) + (n - 2) + (n - 3) = 4 * (n - 2) := by sorry
