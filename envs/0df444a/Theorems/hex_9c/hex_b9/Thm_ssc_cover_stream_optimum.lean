-- Prove2me | Theorems.hex_9c.hex_b9.Thm_ssc_cover_stream_optimum
-- name    : ssc_cover_stream_optimum
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:36:48.227374+00:00
-- url     : https://prove2.me/theorems/9cb9fbc8-b806-5200-a1fe-3e47e5ccb704
-- title:
--   Minimum over all sparse instances
-- statement:
--   The final value of the folded stream yields the exact optimum or the distinguished output for infeasibility.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 4

import Definitions.hex_c1.hex_1a.Def_SscCoverOptimum
open Ssc Ssc.CoverOptimum Ssc.CoverParameters

theorem ssc_cover_stream_optimum {n m : ℕ} (sets : Fin m→Finset (Fin n)) (k : ℕ) (arity : ∀j,(sets j).card≤k) :
    coverAnswer sets (CoverMinimum.finalValue n (value sets (parts sets k) (n+1))) := by sorry
