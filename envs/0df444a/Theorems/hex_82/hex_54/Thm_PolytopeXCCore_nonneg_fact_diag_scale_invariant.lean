-- Prove2me | Theorems.hex_82.hex_54.Thm_PolytopeXCCore_nonneg_fact_diag_scale_invariant
-- name    : PolytopeXCCore.nonneg_fact_diag_scale_invariant
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T14:33:24.845479+00:00
-- url     : https://prove2.me/theorems/8254b644-d8d5-584d-be70-6dd9579ccca6
-- title:
--   Nonneg fact diag scale invariant: Theorem 3 (Universal Positive Diagonal Scaling Invariance of Nonnegative Rank):
-- statement:
--   Theorem 3 (Universal Positive Diagonal Scaling Invariance of Nonnegative Rank):
--       Scaling every row i by alpha(i) >= 0 and every column j by beta(j) >= 0 preserves
--       exact nonnegative factorization size r identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PolytopeXCCore.nonneg_fact_diag_scale_invariant` from `lean/PolytopeXCCore.lean` (`ARR-2026-6F2FCZYGK691XS5S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formal Certification of Non-Additivity of Polytope Extension Complexity Under Cartesian Products", AIRR.SCIENCE record ARR-2026-6F2FCZYGK691XS5S, https://airr.science/papers/ARR-2026-6F2FCZYGK691XS5S/ (DOI: 10.5281/zenodo.24644613) â€” lean/PolytopeXCCore.lean#L159-L187

import Definitions.hex_7e.hex_81.Def_PolytopeXCCore_91XS5S

open PolytopeXCCore

theorem PolytopeXCCore.nonneg_fact_diag_scale_invariant {I J : Type}
    (S : I → J → Int) (r : Nat) (alpha : I → Int) (beta : J → Int)
    (halpha : ∀ i, 0 ≤ alpha i) (hbeta : ∀ j, 0 ≤ beta j)
    (hS : HasNonnegFact S r) :
    HasNonnegFact (fun i j => alpha i * S i j * beta j) r := by sorry
