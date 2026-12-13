-- Prove2me | Theorems.hex_8a.hex_72.Thm_SP4Compression_genLoop_changeBase_pair_ge2
-- name    : SP4Compression.genLoop_changeBase_pair_ge2
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-13T07:58:04.921652+00:00
-- url     : https://prove2.me/theorems/8a725d72-3c00-5959-9870-94812148d873
-- title:
--   Collar pair for changing basepoint in higher homotopy groups
-- statement:
--   The collar pair underlying change of basepoint in higher homotopy groups. Let Y be a topological space, let y and y' be points of Y joined by a path p, and let k be a natural number. We ask for maps F and G between generalized (k+2)-loops based at y and at y', obtained topologically by pushing a loop into the interior of the cube and running along p on a thin collar of the boundary. The required properties are that F and G preserve and reflect homotopy relative to the cube boundary, and that the composites G∘F and F∘G are homotopic relative to the boundary to the respective identity loops. These are exactly the data needed to descend to an isomorphism of homotopy groups. Mathlib provides the analogous collar for ordinary paths (degree-one fundamental group) but not for generalized loops in degree at least two, so this atomic geometric input is transplanted here as an open goal.
-- source:
--   A. Hatcher, Algebraic Topology (2002), §4.1; Mathlib Topology/Homotopy/HomotopyGroup.

import Mathlib.Topology.Homotopy.HomotopyGroup

set_option autoImplicit false

universe v

namespace SP4Compression

/-- The collar-pair atomic gap behind change of basepoint in degree at least two.

Along a path `p : Path y y'`, the classical construction gives maps `F` and `G`
between based generalized `(k+2)`-loops at `y` and at `y'`, obtained by pushing
the loop into the interior of the cube and using `p` on a thin collar of the
boundary.  `F` and `G` preserve and reflect relative-boundary homotopy, and
they are inverses up to relative-boundary homotopy.  This is exactly the data
needed to transport triviality of higher homotopy groups along a path.

Mathlib has such whisker/collar constructions only for ordinary paths
(`FundamentalGroup` in degree one), not for `GenLoop (Fin n)` with `n ≥ 2`,
so the collar pair is transplanted here as an open goal. -/
theorem genLoop_changeBase_pair_ge2 (Y : Type v) [TopologicalSpace Y]
    (y y' : Y) (p : Path y y') (k : ℕ) :
    ∃ F : GenLoop (Fin (k+2)) Y y → GenLoop (Fin (k+2)) Y y',
      ∃ G : GenLoop (Fin (k+2)) Y y' → GenLoop (Fin (k+2)) Y y,
        (∀ g g', GenLoop.Homotopic g g' ↔ GenLoop.Homotopic (F g) (F g')) ∧
        (∀ g g', GenLoop.Homotopic g g' ↔ GenLoop.Homotopic (G g) (G g')) ∧
        (∀ g, Nonempty (GenLoop.Homotopic (G (F g)) g)) ∧
        (∀ g', Nonempty (GenLoop.Homotopic (F (G g')) g')) := by
  sorry

end SP4Compression
