-- Prove2me | Theorems.hex_68.hex_c0.Thm_PvsNP_stationary_eraser_padding_implies_endpoint_group_products
-- name    : PvsNP.stationary_eraser_padding_implies_endpoint_group_products
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T19:34:09.796116+00:00
-- url     : https://prove2.me/theorems/68c0ebc5-3aa7-5210-866e-22a459112ce8
-- title:
--   Commuting eraser padding forces group weights to depend on endpoints
-- statement:
--   In a directed graph rooted at a vertex that reaches every vertex and is reachable from each, suppose every rooted loop can be padded on both sides by background powers so its resulting product is conjugate to the corresponding pure background power by an element commuting with the background. Then every path product is determined by its length and its two endpoint potentials. The group may be noncommutative and infinite.
-- source:
--   Ordered conservation across a stationary erasing seam and the rooted-walk group potential criterion.

import Definitions.hex_75.hex_09.Def_PvsNP_GroupBoundaryFluxInterface

set_option autoImplicit false

open PvsNP.GroupBoundaryFlux

theorem PvsNP.stationary_eraser_padding_implies_endpoint_group_products {Vertex Edge G : Type} [Group G] {src dst : Edge → Vertex}
    (label : Edge → G) (root : Vertex)
    (outPath : ∀ a, Walk src dst root a) (backPath : ∀ a, Walk src dst a root)
    (background : G)
    (erases : ∀ cycle : Walk src dst root root, ∃ l r : ℕ, ∃ q : G, Commute q background ∧
      background ^ l * cycle.weight label * background ^ r =
        q⁻¹ * background ^ (l + cycle.length + r) * q) :
    ∃ potential : Vertex → G, ∀ {a b : Vertex} (path : Walk src dst a b),
      path.weight label = (potential a)⁻¹ * background ^ path.length * potential b := by sorry
