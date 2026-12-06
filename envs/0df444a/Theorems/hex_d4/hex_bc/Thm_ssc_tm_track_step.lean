-- Prove2me | Theorems.hex_d4.hex_bc.Thm_ssc_tm_track_step
-- name    : ssc_tm_track_step
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:07.104164+00:00
-- url     : https://prove2.me/theorems/d4bc6bf7-e894-50cf-be76-021a4047dbcb
-- title:
--   Simulation of one TM0 transition on alternating cells
-- statement:
--   Each original write takes one transition and each original move takes two on the alternating work track of an ordinary single tape. The other track is preserved at every address.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Computation model, protected work tape

import Definitions.hex_de.hex_08.Def_SscTrack

theorem ssc_tm_track_step {q : ℕ} (M : Ssc.Machine q) {base lo hi : ℤ}
    {x y : Ssc.Cfg q × ℤ} (w : Ssc.Cfg (Ssc.trackStates q) × ℤ) (rel : Ssc.OnTrack base lo hi x w)
    (within : lo≤x.2 ∧ x.2≤hi) (action : Ssc.advance M x=some y) (after : lo≤y.2 ∧ y.2≤hi) :
    ∃ (n : ℕ) (v : Ssc.Cfg (Ssc.trackStates q) × ℤ), 1≤n ∧ n≤2 ∧
      Ssc.Segment (Ssc.trackMachine M) (base+2*lo) (base+2*hi) w n v ∧ Ssc.OnTrack base lo hi y v ∧
      ∀ i : ℤ, Ssc.cell v (base+2*i+1)=Ssc.cell w (base+2*i+1) := by sorry
