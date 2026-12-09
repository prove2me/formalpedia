-- Prove2me | Theorems.hex_a2.hex_0b.Thm_DownwardClosedDelegationCore_popoviciu_variance_bound
-- name    : DownwardClosedDelegationCore.popoviciu_variance_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T04:57:40.88125+00:00
-- url     : https://prove2.me/theorems/a20b4a6e-a872-5996-b0e3-f0afbe6f849d
-- title:
--   Popoviciu variance bound: Theorem 3 (Universal Arbitrary-n Popoviciu / Clipped-Variance Upper Bound):
-- statement:
--   Theorem 3 (Universal Arbitrary-n Popoviciu / Clipped-Variance Upper Bound):
--       For EVERY n : Nat, ANY upper bound M >= 0, and ANY bounded values v : Fin n -> Int
--       with 0 <= v_i <= M for all i, the cleared-denominator variance satisfies:
--         4 * (n * sum v_i^2 - (sum v_i)^2) <= n^2 * M^2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DownwardClosedDelegationCore.popoviciu_variance_bound` from `lean/DownwardClosedDelegationCore.lean` (`ARR-2026-33WRPE9H2N84PR9Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds", AIRR.SCIENCE record ARR-2026-33WRPE9H2N84PR9Q, https://airr.science/papers/ARR-2026-33WRPE9H2N84PR9Q/ (DOI: 10.5281/zenodo.24645622) â€” lean/DownwardClosedDelegationCore.lean#L215-L267

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q

open DownwardClosedDelegationCore

theorem DownwardClosedDelegationCore.popoviciu_variance_bound {n : Nat} (M : Int) (v : Fin n → Int)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ M) :
    let S := sumFin v
    4 * ((n : Int) * sumFin (fun i => v i * v i) - S * S) ≤
      ((n : Int) * M) * ((n : Int) * M) := by sorry
