-- Prove2me | Theorems.hex_ab.hex_cf.Thm_LinearSwapRegretCore_path_length_and_cauchy_schwarz
-- name    : LinearSwapRegretCore.path_length_and_cauchy_schwarz
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T06:53:24.063914+00:00
-- url     : https://prove2.me/theorems/abcf85b1-e8a2-51f5-bc27-81bb76bfc18a
-- title:
--   Path length and cauchy schwarz: Theorem 1 (Universal Lemma 3 Path-Length Bridge & Arbitrary-Player Cauchy-Schwarz):
-- statement:
--   Theorem 1 (Universal Lemma 3 Path-Length Bridge & Arbitrary-Player Cauchy-Schwarz):
--       (a) For ALL a, b : Int, (a + b)^2 <= 2 * (a^2 + b^2);
--       (b) For EVERY player count n : Nat and ALL x : Fin n -> Int:
--             (sum_{i < n} x_i)^2 <= n * sum_{i < n} x_i^2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LinearSwapRegretCore.path_length_and_cauchy_schwarz` from `lean/LinearSwapRegretCore.lean` (`ARR-2026-5G4EGTRH2N9FGTXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Adjugate Perron, Treeplex Stability, and UTC Separation Certificates for Sub-Sqrt(T) Linear Swap Regret in Polyhedral Games", AIRR.SCIENCE record ARR-2026-5G4EGTRH2N9FGTXD, https://airr.science/papers/ARR-2026-5G4EGTRH2N9FGTXD/ (DOI: 10.5281/zenodo.24646550) â€” lean/LinearSwapRegretCore.lean#L45-L113

import Definitions.hex_71.hex_53.Def_LinearSwapRegretCore_9FGTXD

open LinearSwapRegretCore

theorem LinearSwapRegretCore.path_length_and_cauchy_schwarz {n : Nat} (a b : Int) (x : Fin n → Int) :
    ((a + b) * (a + b) ≤ 2 * (a * a + b * b)) ∧
    (sumFin x * sumFin x ≤ (n : Int) * sumFin (fun i => x i * x i)) := by sorry
