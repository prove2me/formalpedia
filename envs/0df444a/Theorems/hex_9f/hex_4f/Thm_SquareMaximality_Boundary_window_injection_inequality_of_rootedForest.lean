-- Prove2me | Theorems.hex_9f.hex_4f.Thm_SquareMaximality_Boundary_window_injection_inequality_of_rootedForest
-- name    : SquareMaximality.Boundary.window_injection_inequality_of_rootedForest
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:17:06.631977+00:00
-- url     : https://prove2.me/theorems/9f4fe1f5-e9dd-51c5-bb60-fb3e07487371
-- title:
--   Boundary: window injection inequality of rooted Forest
-- statement:
--   Consequently, the manuscript's window-injection inequality holds.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SlidingInjection.lean#L601-L606
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SlidingInjection.lean#L601-L606

import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Definitions.hex_80.hex_50.Def_SquareMaximality_Boundary_SlidingInjection
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.window_injection_inequality_of_rootedForest {R S p : ℕ}
    {V : Finset LatticePoint} (F : BoundaryRootedRunForest R S V) :
    (∑ x ∈ validWindowStarts R p,
        (internalRunStarts S (horizontalSection R S p V x)).card) ≤
      verticalInternalRunCount R S V := by sorry
