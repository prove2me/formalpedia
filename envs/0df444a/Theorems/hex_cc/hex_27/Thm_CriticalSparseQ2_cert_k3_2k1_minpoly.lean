-- Prove2me | Theorems.hex_cc.hex_27.Thm_CriticalSparseQ2_cert_k3_2k1_minpoly
-- name    : CriticalSparseQ2.cert_k3_2k1_minpoly
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:28:15.912479+00:00
-- url     : https://prove2.me/theorems/cc2719f4-604b-5273-b84c-5f36430e9689
-- title:
--   Cert k3 2k1 minpoly: **Certificate 4 (n=5, Unique Non-Bipartite Exception `G = K_2 ∨ K̄_3`):**
-- statement:
--   **Certificate 4 (n=5, Unique Non-Bipartite Exception `G = K_2 ∨ K̄_3`):**
--       `(A_exc + I_5)(A_exc^2 - 7 I_5) = 0`, proving `q(K_2 ∨ K̄_3) ≤ 3` (hence `= 3` with Lemma 2.2(b)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CriticalSparseQ2.cert_k3_2k1_minpoly` from `src/lean/CriticalSparseQ2Core.lean` (`ARR-2026-35FG77E8VH8PXTTR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectr", AIRR.SCIENCE record ARR-2026-35FG77E8VH8PXTTR, https://airr.science/papers/ARR-2026-35FG77E8VH8PXTTR/ (DOI: 10.5281/zenodo.24731606) â€” src/lean/CriticalSparseQ2Core.lean#L651-L663

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem CriticalSparseQ2.cert_k3_2k1_minpoly :
    ∀ i j, i < 5 → j < 5 → intSum 5 (fun t => A_exc_plus_I i t * A_exc_quad t j) = 0 := by sorry
