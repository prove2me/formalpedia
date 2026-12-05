-- Prove2me | Theorems.hex_76.hex_6b.Thm_MindUpload_Replication_commonClockOffset_unpaired_iff_rankIntervals
-- name    : MindUpload.Replication.commonClockOffset_unpaired_iff_rankIntervals
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-05T04:38:39.048654+00:00
-- url     : https://prove2.me/theorems/766b8cba-378c-5ad8-a077-696586ad0c64
-- title:
--   Which clock offsets are compatible with two timestamp logs after their pairing is lost?
-- statement:
--   Two benchmark runs record the same number $n$ of synchronization events, in common integer time units. Event identifiers have been lost, but every event is assumed to have exactly one counterpart in the other log. Sort timestamps from each log nondecreasingly, denoting them by $a_i$ and $b_i$. Equal timestamps may occur. For a proposed integer clock offset $o$, say that a bijection $\pi$ is feasible when each residual $a_i-b_{\pi(i)}-o$ lies between $-E$ and $L$, where $E,L$ are the early and late tolerance widths.
--
--   Prove that the full set of compatible offsets is the intersection of the rankwise intervals
--   $$
--   \bigcap_{i=1}^n \left[a_i-b_i-L,\ a_i-b_i+E\right]\cap\mathbb Z.
--   $$
--   Equivalently, at each compatible offset, pairing the $i$-th sorted event of one log with the $i$-th of the other is itself a feasible witness. The formal statement allows arbitrary integer endpoints, including empty tolerance intervals; the empty log imposes no constraint. This test can rule out compatibility without knowing the event labels. It does not recover the true correspondence, permit dropped events or clock-rate drift, or prove that tests reproduce the same behavior.
-- source:
--   https://mind-upload.com/action.html

import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.Group.Int

namespace MindUpload.Replication

theorem commonClockOffset_unpaired_iff_rankIntervals {n : ℕ}
    (first second : Fin n → ℤ) (hfirst : Monotone first) (hsecond : Monotone second)
    (early late offset : ℤ) :
    (∃ π : Equiv.Perm (Fin n), ∀ i,
      -early ≤ first i - second (π i) - offset ∧
      first i - second (π i) - offset ≤ late) ↔
    ∀ i, first i - second i - late ≤ offset ∧ offset ≤ first i - second i + early := by sorry
end MindUpload.Replication
