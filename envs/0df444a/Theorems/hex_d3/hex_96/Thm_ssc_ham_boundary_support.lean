-- Prove2me | Theorems.hex_d3.hex_96.Thm_ssc_ham_boundary_support
-- name    : ssc_ham_boundary_support
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:54.556085+00:00
-- url     : https://prove2.me/theorems/d396ccdf-5c38-5864-8ce3-a34fc65eb338
-- title:
--   Every boundary component of a connected extension meets the support
-- statement:
--   Whenever supported edges connect the full vertex set in the presence of a boundary, every boundary component contains a supported vertex.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1, membership in the minimum boundary family, p. 12

import Definitions.hex_52.hex_20.Def_SscHamCompression

open Ssc Ssc.HamCuts

theorem ssc_ham_boundary_support {U V : Type*} (p : U→V) (a : U) (E : EdgeRelation U) (R : EdgeRelation V)
    (h : Connected (p a) (joined (embedRelation p E) R)) : touches p R := by sorry
