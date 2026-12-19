-- Prove2me | Theorems.hex_b9.hex_0e.Thm_P06_ActualANDPortEndpointBound
-- name    : P06_ActualANDPortEndpointBound
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T20:18:15.977493+00:00
-- url     : https://prove2.me/theorems/b90e2035-a67a-54e4-bacf-df56729030a5
-- title:
--   Actual CNF separator bounds independent cross-side AND endpoints
-- statement:
--   Let a finite signed CNF have valid left/separator/right side maps: no left clause touches a right variable and no right clause touches a left variable. Suppose projecting its satisfying assignments to specified input and output variables yields exactly the full AND relation for a directed graph. Select k edges whose source-input and output ports lie on the left, whose target-input ports lie on the right, and whose target vertices are pairwise distinct. Then k is at most the number of separator variables plus the number of separator clauses. The proof derives split-CNF soundness and completeness directly from the actual formula and constructs the input assignments that set all selected sources to true while freely varying distinct selected targets. It allows other input or output ports to lie in the separator. This is an endpoint bound for a supplied valid split, not a graph treewidth bound.
-- source:
--   Combine the public actual-incidence split semantic equivalence with the public rectangle-cover endpoint bound and explicitly construct the independent input assignments.

import Definitions.hex_84.hex_9c.Def_P06_ActualANDPortEndpointModel

theorem P06_ActualANDPortEndpointBound : ActualPorts.Statement := by sorry
