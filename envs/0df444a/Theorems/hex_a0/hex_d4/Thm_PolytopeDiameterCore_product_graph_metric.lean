-- Prove2me | Theorems.hex_a0.hex_d4.Thm_PolytopeDiameterCore_product_graph_metric
-- name    : PolytopeDiameterCore.product_graph_metric
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:01:01.183747+00:00
-- url     : https://prove2.me/theorems/a0d411cb-beac-54f6-b026-793b82ae2a59
-- title:
--   Product graph metric: Theorem 3 (Universal Cartesian-Product Graph Metric Symmetry & Triangle Inequality):
-- statement:
--   Theorem 3 (Universal Cartesian-Product Graph Metric Symmetry & Triangle Inequality):
--       For any two symmetric metrics d1 on V1 and d2 on V2 obeying the triangle inequality,
--       the L1 product distance dP((u1,u2),(v1,v2)) := d1 u1 v1 + d2 u2 v2 is symmetric and
--       satisfies the triangle inequality universally!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PolytopeDiameterCore.product_graph_metric` from `lean/PolytopeDiameterCore.lean` (`ARR-2026-3YQHMT7VSV82FRE5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Kernel and Exact Zero-Float Certificates for OpenAI's Superpolynomial Simple Polytope Diameter", AIRR.SCIENCE record ARR-2026-3YQHMT7VSV82FRE5, https://airr.science/papers/ARR-2026-3YQHMT7VSV82FRE5/ (DOI: 10.5281/zenodo.24651627) â€” lean/PolytopeDiameterCore.lean#L75-L92

import Definitions.hex_c5.hex_57.Def_PolytopeDiameterCore_82FRE5

open PolytopeDiameterCore

theorem PolytopeDiameterCore.product_graph_metric {V1 V2 : Type}
    (d1 : V1 → V1 → Nat) (d2 : V2 → V2 → Nat)
    (hs1 : ∀ a b, d1 a b = d1 b a) (hs2 : ∀ a b, d2 a b = d2 b a)
    (ht1 : ∀ a b c, d1 a c ≤ d1 a b + d1 b c) (ht2 : ∀ a b c, d2 a c ≤ d2 a b + d2 b c) :
    let dP := fun (p q : V1 × V2) => d1 p.1 q.1 + d2 p.2 q.2
    (∀ p q, dP p q = dP q p) ∧
    (∀ p q r, dP p r ≤ dP p q + dP q r) := by sorry
