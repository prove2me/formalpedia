-- Prove2me | Theorems.hex_64.hex_66.Thm_OAI_PolynomialVacuumBridge_Corridor_star_boundary_cycle_turn
-- name    : OAI.PolynomialVacuumBridge.Corridor.star_boundary_cycle_turn
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T12:03:27.039378+00:00
-- url     : https://prove2.me/theorems/6466172f-fd5a-4653-818e-c016780866b2
-- title:
--   The star boundary loop of a convex domain turns once positively
-- statement:
--   A finite vertex set $D$ is admissibly convex if there are integers $\ell_k<h_k$ ($k=0,1,2$) such that $v\in D$ exactly when $\ell_k<t_k(v)<h_k$ for the three tiling coordinates $t_0=2y/\sqrt3$, $t_1=x-y/\sqrt3+\frac12$, $t_2=x+y/\sqrt3+\frac12$ of the position $(x,y)$ of $v$. The star faces of $D$ are the hexagons adjacent to some vertex of $D$; following the boundary of this face set with the star faces on the right gives the star boundary walk. Let $D$ be admissibly convex and let $g$ be a germ on the star face boundary. If following the star boundary for $n>0$ steps from $g$ gives a simple closed walk, then its turn word $W$ satisfies
--   $$
--   \mathrm{turnUnits}(W)=6 .
--   $$
--
--   The boundary of the star faces is a counterclockwise simple loop.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/HoneycombCorridor/BoundaryCharge.lean#L86-L102

import Mathlib
import Definitions.hex_67.hex_8d.Def_HoneycombBridgeFiniteness
import Definitions.hex_1a.hex_ef.Def_OAI_Combinatorics_HoneycombCorridor_Basic
import Definitions.hex_a3.hex_71.Def_OAI_Combinatorics_HoneycombCorridor_Excursions
import Definitions.hex_e4.hex_3b.Def_OAI_Combinatorics_HoneycombCorridor_IntegerPotential
import Definitions.hex_4c.hex_b6.Def_OAI_Combinatorics_HoneycombCorridor_EdgeFlow
import Definitions.hex_db.hex_58.Def_OAI_Combinatorics_HoneycombCorridor_Contours
import Definitions.hex_21.hex_9b.Def_OAI_Combinatorics_HoneycombCorridor_Cells
import Definitions.hex_05.hex_2b.Def_OAI_Combinatorics_HoneycombCorridor_RationalPotential
import Definitions.hex_f7.hex_61.Def_OAI_Combinatorics_HoneycombCorridor_Currents
import Definitions.hex_82.hex_c0.Def_OAI_Combinatorics_HoneycombCorridor_PotentialSupport
import Definitions.hex_6e.hex_d4.Def_OAI_Combinatorics_HoneycombCorridor_Incidence
import Definitions.hex_db.hex_9d.Def_OAI_Combinatorics_HoneycombCorridor_Curvature
import Definitions.hex_31.hex_05.Def_OAI_Combinatorics_HoneycombCorridor_Polygons
import Definitions.hex_c0.hex_29.Def_OAI_Combinatorics_HoneycombCorridor_CollisionPhase
import Definitions.hex_b6.hex_91.Def_OAI_Combinatorics_HoneycombCorridor_CycleSplice
import Definitions.hex_e6.hex_b8.Def_OAI_Combinatorics_HoneycombCorridor_CollisionHistories
import Definitions.hex_c0.hex_cf.Def_OAI_Combinatorics_HoneycombCorridor_PolygonGeometry
import Definitions.hex_e5.hex_9c.Def_OAI_Combinatorics_HoneycombCorridor_CollisionCancellation
import Definitions.hex_fd.hex_e1.Def_OAI_Combinatorics_HoneycombCorridor_Traversals
import Definitions.hex_7e.hex_6f.Def_OAI_Combinatorics_HoneycombCorridor_ReturnCycles
import Definitions.hex_03.hex_c8.Def_OAI_Combinatorics_HoneycombCorridor_CollisionStems
import Definitions.hex_ba.hex_88.Def_OAI_Combinatorics_HoneycombCorridor_CollisionGrouping
import Definitions.hex_f5.hex_e7.Def_OAI_Combinatorics_HoneycombCorridor_Convexity
import Definitions.hex_73.hex_93.Def_OAI_Combinatorics_HoneycombCorridor_FaceBoundary
import Definitions.hex_6c.hex_de.Def_OAI_Combinatorics_HoneycombCorridor_BoundaryCharge

open OAI OAI.PolynomialVacuumBridge OAI.PolynomialVacuumBridge.Corridor

theorem OAI.PolynomialVacuumBridge.Corridor.star_boundary_cycle_turn (D : Finset Vertex) (hD : AdmissiblyConvex D)
    (g : FaceBoundary (starFaces D)) (n : ℕ) (hn : 0 < n)
    (hN : (traced g.val (faceBoundaryWord (starFaces D) g n)).Nodup)
    (hc : terminalGerm g.val (faceBoundaryWord (starFaces D) g n) = g.val) :
    turnUnits (faceBoundaryWord (starFaces D) g n) = 6 := by sorry
