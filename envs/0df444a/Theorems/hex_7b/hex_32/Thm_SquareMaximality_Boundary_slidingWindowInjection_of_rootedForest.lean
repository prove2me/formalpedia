-- Prove2me | Theorems.hex_7b.hex_32.Thm_SquareMaximality_Boundary_slidingWindowInjection_of_rootedForest
-- name    : SquareMaximality.Boundary.slidingWindowInjection_of_rootedForest
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:17:06.591281+00:00
-- url     : https://prove2.me/theorems/7b328556-4068-595f-94e8-13c122db4112
-- title:
--   Boundary: sliding Window Injection of rooted Forest
-- statement:
--   The rooted-forest construction discharges the sole predicate left in `Windows2D`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SlidingInjection.lean#L588-L591
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SlidingInjection.lean#L588-L591

import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Definitions.hex_80.hex_50.Def_SquareMaximality_Boundary_SlidingInjection
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.slidingWindowInjection_of_rootedForest {R S p : ℕ} {V : Finset LatticePoint}
    (F : BoundaryRootedRunForest R S V) :
    SlidingWindowInjection R S p V := by sorry
