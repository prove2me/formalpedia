-- Prove2me | Theorems.hex_61.hex_e8.Thm_PvsNP_local_group_flux_iff_finitely_many_rooted_walks
-- name    : PvsNP.local_group_flux_iff_finitely_many_rooted_walks
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T19:34:10.960487+00:00
-- url     : https://prove2.me/theorems/61e803a1-43a1-5717-8130-a5f03688dc33
-- title:
--   Local group flux is equivalent to conjugacy on chosen rooted loops
-- statement:
--   In a directed graph with old and new group labels, choose a root, a path to each vertex and a return path. A local group potential relates all edges exactly when a single element conjugates the old product to the new product on the chosen roundtrip at each vertex and the chosen routed loop through each edge.
-- source:
--   Ordered local flux and simultaneous conjugacy of finite overlap-graph walks.

import Definitions.hex_75.hex_09.Def_PvsNP_GroupBoundaryFluxInterface

set_option autoImplicit false

open PvsNP.GroupBoundaryFlux

theorem PvsNP.local_group_flux_iff_finitely_many_rooted_walks {Vertex Edge G : Type} [Group G] {src dst : Edge → Vertex}
    (old next : Edge → G) (root : Vertex)
    (outPath : ∀ a, Walk src dst root a) (backPath : ∀ a, Walk src dst a root) :
    (∃ potential : Vertex → G, localFlux (src := src) (dst := dst) old next potential) ↔
      ∃ g : G,
        (∀ a, let cycle := (outPath a).append (backPath a)
              cycle.weight next = g⁻¹ * cycle.weight old * g) ∧
        (∀ e, let cycle := ((outPath (src e)).append (Walk.single e)).append (backPath (dst e))
              cycle.weight next = g⁻¹ * cycle.weight old * g) := by sorry
