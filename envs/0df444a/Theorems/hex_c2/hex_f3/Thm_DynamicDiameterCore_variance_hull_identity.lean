-- Prove2me | Theorems.hex_c2.hex_f3.Thm_DynamicDiameterCore_variance_hull_identity
-- name    : DynamicDiameterCore.variance_hull_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:37:59.261448+00:00
-- url     : https://prove2.me/theorems/c2f3f46a-8ba5-558c-8271-77ea78267e73
-- title:
--   Variance hull identity: Theorem 3 (Universal Cleared-Denominator Variance-Hull Nonnegativity Identity):
-- statement:
--   Theorem 3 (Universal Cleared-Denominator Variance-Hull Nonnegativity Identity):
--       For EVERY n in Nat and ANY scalar coordinate sequence x : Fin n -> Int with sum S = sumFin x:
--         sum_{i < n} (n * x_i - S)^2 = n^2 * sum_{i < n} x_i^2 - n * S^2 >= 0!
--       Hence n * sum x_i^2 >= S^2 universally!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DynamicDiameterCore.variance_hull_identity` from `lean/DynamicDiameterCore.lean` (`ARR-2026-2ARNEBQZT19X0R7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Variance-Hull, Two-Cap Mask, and Factor-Two Certificates for Euclidean Diameter in Dynamic Streams", AIRR.SCIENCE record ARR-2026-2ARNEBQZT19X0R7E, https://airr.science/papers/ARR-2026-2ARNEBQZT19X0R7E/ (DOI: 10.5281/zenodo.24645657) â€” lean/DynamicDiameterCore.lean#L75-L133

import Definitions.hex_e5.hex_95.Def_DynamicDiameterCore_9X0R7E

open DynamicDiameterCore

theorem DynamicDiameterCore.variance_hull_identity {n : Nat} (x : Fin n → Int) :
    let S := sumFin x
    sumFin (fun i => ((n : Int) * x i - S) * ((n : Int) * x i - S)) =
      (n : Int) * ((n : Int) * sumFin (fun i => x i * x i) - S * S) ∧
    0 ≤ sumFin (fun i => ((n : Int) * x i - S) * ((n : Int) * x i - S)) := by sorry
