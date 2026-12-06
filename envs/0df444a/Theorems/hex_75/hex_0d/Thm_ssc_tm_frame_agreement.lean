-- Prove2me | Theorems.hex_75.hex_0d.Thm_ssc_tm_frame_agreement
-- name    : ssc_tm_frame_agreement
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:03.147351+00:00
-- url     : https://prove2.me/theorems/750d10d9-bb88-5b81-9bc2-b20abfed7a2b
-- title:
--   The copied input has the same contents as a fresh tape on the call interval
-- statement:
--   After clearing the left margin, every cell from b places left of the head onward agrees with a fresh single-tape input, with arbitrary caller data safely outside the interval.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, D.1, protected vertex calls

import Definitions.hex_ba.hex_24.Def_SscCallFrame

theorem ssc_tm_frame_agreement (word left : List Ssc.Symbol) (b : ℕ) (hi base : ℤ) (q : ℕ) :
    Ssc.SameInterval base (-(b:ℤ)) hi (Turing.TM0.init word,0)
      ((⟨0,Ssc.frameTape word left b⟩ : Ssc.Cfg q),base) := by sorry
