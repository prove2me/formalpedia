-- Prove2me | Theorems.hex_d1.hex_2e.Thm_ssc_ham_compressed_connectivity
-- name    : ssc_ham_compressed_connectivity
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:53.758109+00:00
-- url     : https://prove2.me/theorems/d12e7835-12ab-590b-92d8-73b7c8f22dba
-- title:
--   Projection of connected extensions to the support
-- statement:
--   If every boundary component meets the support, full connectivity is equivalent to connectivity on the supported vertices with the induced boundary equivalence relation.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.1, membership in the minimum boundary family, p. 12

import Definitions.hex_52.hex_20.Def_SscHamCompression

open Ssc Ssc.HamCuts

theorem ssc_ham_compressed_connectivity {U V : Type*} (p : U→V) (a : U) (E : EdgeRelation U) (R : EdgeRelation V)
    (full : touches p R) :
    Connected (p a) (joined (embedRelation p E) R) ↔ Connected a (joined E (boundaryOn p R)) := by sorry
