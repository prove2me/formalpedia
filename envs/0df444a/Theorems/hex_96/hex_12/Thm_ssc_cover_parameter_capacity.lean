-- Prove2me | Theorems.hex_96.hex_12.Thm_ssc_cover_parameter_capacity
-- name    : ssc_cover_parameter_capacity
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:34:32.890527+00:00
-- url     : https://prove2.me/theorems/96129a8e-a877-5311-b590-16d38afb58c0
-- title:
--   Capacity of the chosen sparsification parameters
-- statement:
--   For every input size the sum of the small binomial coefficients is strictly below the chosen branching bound.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Sections 3 and 4.1

import Definitions.hex_9e.hex_a0.Def_SscCoverParameters
open Ssc Ssc.CoverParameters

theorem ssc_cover_parameter_capacity (n m k : ℕ) :
    (Finset.range (k*ell n+1)).sum (fun j=>n.choose j)<(d n m k)^(ell n) := by sorry
