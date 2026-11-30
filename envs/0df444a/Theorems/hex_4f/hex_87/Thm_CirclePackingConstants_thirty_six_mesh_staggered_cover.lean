-- Prove2me | Theorems.hex_4f.hex_87.Thm_CirclePackingConstants_thirty_six_mesh_staggered_cover
-- name    : CirclePackingConstants.thirty_six_mesh_staggered_cover
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T04:48:12.606017+00:00
-- url     : https://prove2.me/theorems/4f87250d-60c0-511c-86f5-c3c886f564b6
-- title:
--   A 45-cell staggered Voronoi cover of the 36-point square mesh
-- statement:
--   Let 36 points of $\{0,\ldots,7680\}^2$ satisfy $(|\Delta x|+1)^2+(|\Delta y|+1)^2>1536^2$ for every pair. Consider the 45 sites
--
--   $$C_{r,j}=(640j,384+1152r),\qquad 0\le r\le 6,\quad 0\le j\le 12,\quad r+j\text{ odd}.$$
--
--   Each point admits a nearest site at Euclidean distance at most $754$. The 36 nearest sites can be chosen distinct. Therefore every candidate for the 36-point mesh obstruction occupies 36 of 45 Voronoi cells, leaving exactly nine cells unoccupied.
-- source:
--   Direct lattice covering and separation argument for the 36-point square mesh.

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants

namespace CirclePackingConstants
theorem thirty_six_mesh_staggered_cover (q : Fin 36 → Fin 7681 × Fin 7681)
    (hs : ∀ i j, i ≠ j →
      (1536 : ℤ)^2 < (|(q i).1.val-((q j).1.val:ℤ)|+1)^2+
        (|(q i).2.val-((q j).2.val:ℤ)|+1)^2) :
    let d (i : Fin 36) (a : Fin 7 × Fin 13) : ℤ :=
      ((q i).1.val-640*(a.2.val:ℤ))^2+((q i).2.val-(384+1152*(a.1.val:ℤ)))^2
    (Finset.univ.filter (fun a : Fin 7 × Fin 13 => (a.1.val+a.2.val)%2=1)).card=45 ∧
    ∃ f : Fin 36 → Fin 7 × Fin 13, Function.Injective f ∧
      ∀ i, ((f i).1.val+(f i).2.val)%2=1 ∧ d i (f i) ≤ 754^2 ∧
        ∀ a : Fin 7 × Fin 13, (a.1.val+a.2.val)%2=1 → d i (f i) ≤ d i a := by sorry
end CirclePackingConstants
