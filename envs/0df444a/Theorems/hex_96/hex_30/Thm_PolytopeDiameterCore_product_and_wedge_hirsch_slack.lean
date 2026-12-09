-- Prove2me | Theorems.hex_96.hex_30.Thm_PolytopeDiameterCore_product_and_wedge_hirsch_slack
-- name    : PolytopeDiameterCore.product_and_wedge_hirsch_slack
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:00:28.817877+00:00
-- url     : https://prove2.me/theorems/9630a4b4-ab95-5934-821c-78706f367713
-- title:
--   Product and wedge hirsch slack: Theorem 1 (Universal Product-Polytope Additivity & Klee-Walkup Wedge Slack Invariance):
-- statement:
--   Theorem 1 (Universal Product-Polytope Additivity & Klee-Walkup Wedge Slack Invariance):
--       For ALL integer dimensions and facet counts d1, n1, d2, n2 : Int:
--         (a) Cartesian product Hirsch slack is additive: (n1 + n2) - (d1 + d2) = (n1 - d1) + (n2 - d2);
--         (b) Klee-Walkup k-fold wedge (d -> d + k, n -> n + k) preserves n - d identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PolytopeDiameterCore.product_and_wedge_hirsch_slack` from `lean/PolytopeDiameterCore.lean` (`ARR-2026-3YQHMT7VSV82FRE5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Kernel and Exact Zero-Float Certificates for OpenAI's Superpolynomial Simple Polytope Diameter", AIRR.SCIENCE record ARR-2026-3YQHMT7VSV82FRE5, https://airr.science/papers/ARR-2026-3YQHMT7VSV82FRE5/ (DOI: 10.5281/zenodo.24651627) â€” lean/PolytopeDiameterCore.lean#L12-L19

import Definitions.hex_c5.hex_57.Def_PolytopeDiameterCore_82FRE5

open PolytopeDiameterCore

theorem PolytopeDiameterCore.product_and_wedge_hirsch_slack (d1 n1 d2 n2 k : Int) :
    ((n1 + n2) - (d1 + d2) = (n1 - d1) + (n2 - d2)) ∧
    ((n1 + k) - (d1 + k) = n1 - d1) := by sorry
