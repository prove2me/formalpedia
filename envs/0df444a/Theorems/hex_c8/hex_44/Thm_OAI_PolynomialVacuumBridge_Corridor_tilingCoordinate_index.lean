-- Prove2me | Theorems.hex_c8.hex_44.Thm_OAI_PolynomialVacuumBridge_Corridor_tilingCoordinate_index
-- name    : OAI.PolynomialVacuumBridge.Corridor.tilingCoordinate_index
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T11:59:21.762252+00:00
-- url     : https://prove2.me/theorems/c844913f-0453-4a3c-be69-386cb35795b8
-- title:
--   Tiling coordinates are box indices plus a fractional offset
-- statement:
--   Place $\mathrm{up}(i,j)$ at $\bigl(i+\frac j2,\ (j+\frac13)\frac{\sqrt3}2\bigr)$ and $\mathrm{down}(i,j)$ at $\bigl(i+\frac j2+\frac12,\ (j+\frac23)\frac{\sqrt3}2\bigr)$. The three tiling coordinates of a point $(x,y)$ are $t_0=2y/\sqrt3$, $t_1=x-y/\sqrt3+\frac12$ and $t_2=x+y/\sqrt3+\frac12$. For every vertex $v$ and direction $k$ there is $a\in(0,1)$ with
--   $$
--   t_k(\mathrm{position}(v))=\mathrm{boxIndex}_k(v)+a,
--   $$
--   where the box indices are $(j,i,i+j)$ for $\mathrm{up}(i,j)$ and $(j,i,i+j+1)$ for $\mathrm{down}(i,j)$.
--
--   So no vertex lies on an integer tiling line.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/HoneycombCorridor/Convexity.lean#L17-L47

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

open OAI OAI.PolynomialVacuumBridge OAI.PolynomialVacuumBridge.Corridor

theorem OAI.PolynomialVacuumBridge.Corridor.tilingCoordinate_index (v : Vertex) (k : Fin 3) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      tilingCoordinate k (position v) = (boxIndex v k : ℝ) + a := by sorry
