-- Prove2me | Theorems.hex_c3.hex_8c.Thm_TCS500_Atlas_TCS7488
-- name    : TCS500.Atlas.TCS7488
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:55:18.202374+00:00
-- url     : https://prove2.me/theorems/c38c5823-4343-58bf-9da3-50a35ebb5c9f
-- title:
--   Edge-exchange Gray codes for directed spanning trees (TCS-7488)
-- statement:
--   For every finite loopless simple directed graph and root r admitting an out-arborescence, do all spanning out-arborescences admit an arc-exchange listing?
--
--   A directed graph has a finite nonempty vertex set V and arcs (u,v) with u≠v, at most one arc for each ordered pair; opposite arcs may both occur. The root r∈V is fixed. An out-arborescence is an arc set of size |V|−1 in which r has indegree zero, every other vertex has indegree one, and every vertex is reachable from r along chosen arcs. The graph is promised to contain at least one such set. A listing contains every such arc set exactly once, and consecutive sets differ by deleting one arc and inserting one other arc. There is no last-to-first requirement and no bound on computation. The one-vertex case has the single empty arborescence.
--
--   Give a complete Lean-checked proof of the universal listing proposition or a counterexample and nonexistence proof.
-- source:
--   TCS-7488, Edge-exchange Gray codes for directed spanning trees, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7488. Nastaran Behrooznia; Torsten Mütze Listing Spanning Trees of Outerplanar Graphs by Pivot-Exchanges, Introduction, Problems 1–2. https://drops.dagstuhl.de/storage/00lipics/lipics-vol327-stacs2025/html/LIPIcs.STACS.2025.16/LIPIcs.STACS.2025.16.html. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Graphs.lean (Atlas500.GroupC.TCS7488).

import Definitions.hex_30.hex_ef.Def_TCS500_C_Machines

theorem TCS500.Atlas.TCS7488 :
    Atlas500.GroupC.TCS7488 := by sorry
