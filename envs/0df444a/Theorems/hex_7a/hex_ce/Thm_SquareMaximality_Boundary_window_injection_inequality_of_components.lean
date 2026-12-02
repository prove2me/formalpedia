-- Prove2me | Theorems.hex_7a.hex_ce.Thm_SquareMaximality_Boundary_window_injection_inequality_of_components
-- name    : SquareMaximality.Boundary.window_injection_inequality_of_components
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:17:20.15224+00:00
-- url     : https://prove2.me/theorems/7ace589d-bbd5-5038-85b9-4c92e2f9aacf
-- title:
--   Boundary: window injection inequality of components
-- statement:
--   Equation `window-injection`, now directly from the component hypothesis.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SlidingInjection.lean#L609-L614
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SlidingInjection.lean#L609-L614

import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Definitions.hex_80.hex_50.Def_SquareMaximality_Boundary_SlidingInjection
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.window_injection_inequality_of_components {R S p : ℕ}
    {V : Finset LatticePoint} (hcomp : BoundaryRootedComponents R S V) :
    (∑ x ∈ validWindowStarts R p,
        (internalRunStarts S (horizontalSection R S p V x)).card) ≤
      verticalInternalRunCount R S V := by sorry
