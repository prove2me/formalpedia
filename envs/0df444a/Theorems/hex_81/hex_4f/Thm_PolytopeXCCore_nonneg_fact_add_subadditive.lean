-- Prove2me | Theorems.hex_81.hex_4f.Thm_PolytopeXCCore_nonneg_fact_add_subadditive
-- name    : PolytopeXCCore.nonneg_fact_add_subadditive
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T14:35:29.473091+00:00
-- url     : https://prove2.me/theorems/814f19c0-b344-597d-98be-52553524880a
-- title:
--   Nonneg fact add subadditive: Theorem 2 (Universal Additive Subadditivity of Nonnegative Rank):
-- statement:
--   Theorem 2 (Universal Additive Subadditivity of Nonnegative Rank):
--       If A has a nonnegative factorization of size r1 and B has one of size r2,
--       then their pointwise sum A + B has an EXACT nonnegative factorization of size r1 + r2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PolytopeXCCore.nonneg_fact_add_subadditive` from `lean/PolytopeXCCore.lean` (`ARR-2026-6F2FCZYGK691XS5S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formal Certification of Non-Additivity of Polytope Extension Complexity Under Cartesian Products", AIRR.SCIENCE record ARR-2026-6F2FCZYGK691XS5S, https://airr.science/papers/ARR-2026-6F2FCZYGK691XS5S/ (DOI: 10.5281/zenodo.24644613) â€” lean/PolytopeXCCore.lean#L123-L157

import Definitions.hex_7e.hex_81.Def_PolytopeXCCore_91XS5S

open PolytopeXCCore

theorem PolytopeXCCore.nonneg_fact_add_subadditive {I J : Type}
    (A B : I → J → Int) (r1 r2 : Nat)
    (hA : HasNonnegFact A r1) (hB : HasNonnegFact B r2) :
    HasNonnegFact (fun i j => A i j + B i j) (r1 + r2) := by sorry
