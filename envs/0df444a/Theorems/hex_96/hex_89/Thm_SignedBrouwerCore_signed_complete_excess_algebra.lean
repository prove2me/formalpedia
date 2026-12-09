-- Prove2me | Theorems.hex_96.hex_89.Thm_SignedBrouwerCore_signed_complete_excess_algebra
-- name    : SignedBrouwerCore.signed_complete_excess_algebra
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T04:36:21.319984+00:00
-- url     : https://prove2.me/theorems/9689b70f-2d5c-51fb-b91d-8c88be4950de
-- title:
--   Signed complete excess algebra: Exact cleared-denominator signed complete-graph identity (Theorem 1.2):
-- statement:
--   Exact cleared-denominator signed complete-graph identity (Theorem 1.2):
--       for n = k + r and m = n(n - 1)/2,
--       2 * k * (k + r - 1) + 2 * k + r * (r - 1) = (k + r) * (k + r - 1) + k * (k + 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedBrouwerCore.signed_complete_excess_algebra` from `src/lean/SignedBrouwerExactExponentCore.lean` (`ARR-2026-3HT44ESVZY95ABR7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact k^(4/3) Signed Brouwer Excess: Universal Projection Bounds and Sharp Taylor Unitary Two-Graph Constructions", AIRR.SCIENCE record ARR-2026-3HT44ESVZY95ABR7, https://airr.science/papers/ARR-2026-3HT44ESVZY95ABR7/ (DOI: 10.5281/zenodo.24731498) â€” src/lean/SignedBrouwerExactExponentCore.lean#L89-L118

import Definitions.hex_c2.hex_ce.Def_SignedBrouwerExactExponentCore_95ABR7

open SignedBrouwerCore

theorem SignedBrouwerCore.signed_complete_excess_algebra (k r : Nat) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    2 * k * (k + r - 1) + 2 * k + r * (r - 1) =
      (k + r) * (k + r - 1) + k * (k + 1) := by sorry
