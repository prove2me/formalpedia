-- Prove2me | Theorems.hex_b5.hex_05.Thm_EmulationTimeReadout_event_gap_deficit
-- name    : EmulationTimeReadout.event_gap_deficit
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-05T00:11:31.215617+00:00
-- url     : https://prove2.me/theorems/b505a336-a5ff-5065-8a5c-c1b3fefb2407
-- title:
--   Exact loss in total variation for a fixed binary event on a finite signed array
-- statement:
--   Take any finite real array d of zero total mass and any subset E of its indices. Write P_i = max(d_i,0) and N_i = max(-d_i,0). Show that the deficit between half the sum of |d_i| and the absolute value of the sum of d_i over E is the smaller of two quantities: positive mass outside E plus negative magnitude inside E, and negative magnitude outside E plus positive mass inside E. In particular E may be empty or full, and d need not itself be the difference of two normalized distributions.
-- source:
--   Finite signed-mass identity motivated by binary decision and variational divergence in M. D. Reid and R. C. Williamson, Information, Divergence and Risk for Binary Experiments, JMLR 12 (2011), https://www.jmlr.org/papers/v12/reid11a.html . The normalization is half of the L1 sum. This exercise evaluates the loss of either orientation for a specified event.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace EmulationTimeReadout
theorem event_gap_deficit (n : Nat) (d : Fin n → ℝ)
    (hzero : (∑ i, d i) = 0) (event : Finset (Fin n)) :
    let pos := fun i => max (d i) 0
    let neg := fun i => max (-d i) 0
    let outside := Finset.univ \ event
    (∑ i, |d i|) / 2 - |∑ i ∈ event, d i| =
      min ((∑ i ∈ outside, pos i) + ∑ i ∈ event, neg i)
          ((∑ i ∈ outside, neg i) + ∑ i ∈ event, pos i) := by sorry
end EmulationTimeReadout
