-- Prove2me | Theorems.hex_af.hex_47.Thm_ssc_ham_local_exponent
-- name    : ssc_ham_local_exponent
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:46:29.329189+00:00
-- url     : https://prove2.me/theorems/af47e1fe-5384-5649-86ed-99f10d9c4bd2
-- title:
--   Exponent for a padded contraction instance
-- statement:
--   Every contraction reached by the physical solver has exponent bounded by a constant times the Hamiltonicity exponent in the original vertex count.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 5.2

import Definitions.hex_f6.hex_3c.Def_SscHamGrowth
import Definitions.hex_bd.hex_1d.Def_SscTourGeometry
open Ssc Ssc.HamWindow Ssc.CoverGrowth

theorem ssc_ham_local_exponent {n : ℕ} (E : Arcs (n+1)) (w u : List Bool) (hn : 2≤n+1) (big : 4096≤H (n+1)) :
    cspExponent (TourNative.chosen (TourNative.changeGuess (TourPlan.child (HamOriginal.env E) w) u)).s≤2048*hamExponent (n+1) := by sorry
