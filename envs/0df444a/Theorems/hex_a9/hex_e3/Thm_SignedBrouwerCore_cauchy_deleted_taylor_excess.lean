-- Prove2me | Theorems.hex_a9.hex_e3.Thm_SignedBrouwerCore_cauchy_deleted_taylor_excess
-- name    : SignedBrouwerCore.cauchy_deleted_taylor_excess
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T04:37:44.118397+00:00
-- url     : https://prove2.me/theorems/a9e39609-d921-5e66-b3d8-d8bef30ba62b
-- title:
--   Cauchy deleted taylor excess: Exact cleared-denominator identity for Cauchy vertex-deleted Taylor subgraphs (Theorem 1.3):
-- statement:
--   Exact cleared-denominator identity for Cauchy vertex-deleted Taylor subgraphs (Theorem 1.3):
--       for any remaining size n' = k + r (k >= 1, r >= 1) with top k eigenvalues n' - 1 + q:
--       2 * [k * (k + r - 1 + q)] + r * (r - 1) = (k + r) * (k + r - 1) + k * (k + 1) + 2 * k * (q - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedBrouwerCore.cauchy_deleted_taylor_excess` from `src/lean/SignedBrouwerExactExponentCore.lean` (`ARR-2026-3HT44ESVZY95ABR7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact k^(4/3) Signed Brouwer Excess: Universal Projection Bounds and Sharp Taylor Unitary Two-Graph Constructions", AIRR.SCIENCE record ARR-2026-3HT44ESVZY95ABR7, https://airr.science/papers/ARR-2026-3HT44ESVZY95ABR7/ (DOI: 10.5281/zenodo.24731498) â€” src/lean/SignedBrouwerExactExponentCore.lean#L216-L229

import Definitions.hex_c2.hex_ce.Def_SignedBrouwerExactExponentCore_95ABR7

open SignedBrouwerCore

theorem SignedBrouwerCore.cauchy_deleted_taylor_excess (k r q : Nat) (hk : 1 ≤ k) (hr : 1 ≤ r) (hq : 1 ≤ q) :
    2 * (k * (k + r - 1 + q)) + r * (r - 1) =
      (k + r) * (k + r - 1) + k * (k + 1) + 2 * (k * (q - 1)) := by sorry
