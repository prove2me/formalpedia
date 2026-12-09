-- Prove2me | Theorems.hex_9e.hex_30.Thm_ExtComplexityCore_fooling_set_injective_witness
-- name    : ExtComplexityCore.fooling_set_injective_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:38:49.113113+00:00
-- url     : https://prove2.me/theorems/9e30b7a8-7c6b-5779-855a-a453e54b9dd0
-- title:
--   Fooling set injective witness: Theorem 3 (Universal Fooling-Set Lower Bound on Nonnegative Rank):
-- statement:
--   Theorem 3 (Universal Fooling-Set Lower Bound on Nonnegative Rank):
--       If a k x k nonnegative matrix S has strictly positive diagonal S i i > 0 and
--       zero off-diagonal S i j = 0 (for i != j), and admits a nonnegative factorization of size r,
--       then EVERY diagonal index i maps injectively to a distinct rank-1 factor k_i : Fin r!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExtComplexityCore.fooling_set_injective_witness` from `lean/ExtComplexityCore.lean` (`ARR-2026-0WKHQBJJDA8C4VPT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Rational and Constructive Lean 4 Certificates for Non-Additivity of Extension Complexity Under Cartesian Products", AIRR.SCIENCE record ARR-2026-0WKHQBJJDA8C4VPT, https://airr.science/papers/ARR-2026-0WKHQBJJDA8C4VPT/ (DOI: 10.5281/zenodo.24651623) â€” lean/ExtComplexityCore.lean#L228-L268

import Definitions.hex_79.hex_23.Def_ExtComplexityCore_8C4VPT

open ExtComplexityCore

theorem ExtComplexityCore.fooling_set_injective_witness {k r : Nat} (S : Fin k → Fin k → Int)
    (hdiag : ∀ i, 0 < S i i)
    (hoff : ∀ i j, i ≠ j → S i j = 0)
    (hfact : HasNonnegFact S r) :
    ∃ g : Fin k → Fin r, ∀ i j : Fin k, g i = g j → i = j := by sorry
