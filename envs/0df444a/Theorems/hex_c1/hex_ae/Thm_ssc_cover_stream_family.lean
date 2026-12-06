-- Prove2me | Theorems.hex_c1.hex_ae.Thm_ssc_cover_stream_family
-- name    : ssc_cover_stream_family
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:31:25.322645+00:00
-- url     : https://prove2.me/theorems/c1aee538-d7a4-53e4-a239-505a953e7eb0
-- title:
--   Canonical families for streaming
-- statement:
--   The canonical membership decision selects a downward-closed family containing the empty set.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 4.1

import Definitions.hex_d6.hex_be.Def_SscCoverStream
open Ssc

theorem ssc_cover_stream_family {n m : ℕ} (sets : Fin m→Finset (Fin n)) :
    Downward (CoverStream.family sets) ∧ (∅:Finset (Fin m))∈CoverStream.family sets ∧
    ∀S : Finset (Fin m),S∈CoverStream.family sets ↔ canonical sets S := by sorry
