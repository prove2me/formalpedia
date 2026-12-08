-- Prove2me | Theorems.hex_a4.hex_d7.Thm_QuditUnruh_fig1_timeSharing
-- name    : QuditUnruh.fig1_timeSharing
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:52.845284+00:00
-- url     : https://prove2.me/theorems/a4d72493-2e2b-5aac-8f6c-697ccba61b1f
-- title:
--   Fig. 1 claim — the CQ and CE regions of the $1\to k$ qudit cloner strictly beat time-sharing (corrected: $k=1$ excluded)
-- statement:
--   For $d\in\{2,5\}$ and $k\in\{2,5,10\}$, the CQ capacity region of the $1\to k$ universal qudit cloner strictly contains its time-sharing region (the region under the line joining the classical and quantum capacities), and its CE capacity region strictly contains its time-sharing region (the region on the classical side of the line joining purely classical transmission and transmission assisted by one dit of entanglement per use).
--
--   Differences from the source:
--   - correction: the caption covers k = 1, 2, 5, 10 → k ∈ {2, 5, 10}; reason: Cl_{1→1} is the identity channel: its CQ region {C, Q ≥ 0, C + Q ≤ log d} and its CE region {E ≥ 0, C ≤ log d + min(E, log d)} coincide with the time-sharing regions, so "larger" fails at k = 1 (counterexample k = 1, any d)
--   - reading: "larger than that of a time-sharing protocol" → strict containment T ⊂ C (⊆ and ≠); reason: the time-sharing region is contained in the convex capacity region; "larger" is the strict part
--   - reading: time-sharing between "the classical and quantum capacity of the channel" (CQ) and between "purely classical data and classical data assisted by consumption of a dit of entanglement per channel use" (CE) → timeShareCQ / timeShareCE with endpoints ranging over achievable (c, 0), (0, q), resp. (c₀, 0), (c₁, log d) in the capacity region; reason: the capacity regions are closed and bounded, so these are the regions under the straight lines through the capacities, without a real supremum
--   - encoding: logarithm of unspecified base (base d in the figures) → natural logarithm (Real.log, Real.negMulLog with 0 log 0 = 0); reason: every region and point is linear in the entropies, so a change of base rescales both sides of each identity by the same factor
-- source:
--   Jochym-O'Connor, Brádler, Wilde, Trade-off coding for universal qudit cloners motivated by the Unruh effect, arXiv:1103.0286v2, Fig. 1 claim: cloner trade-off coding beats time-sharing (p. 14), p. 14

import Mathlib
import Definitions.hex_e0.hex_00.Def_QuditUnruh_Channel
import Definitions.hex_cc.hex_fa.Def_QuditUnruh_UnruhCloner
import Definitions.hex_12.hex_9e.Def_QuditUnruh_Regions
import Definitions.hex_5a.hex_87.Def_QuditUnruh_Tradeoff

/-!
Jochym-O'Connor, Brádler, Wilde, arXiv:1103.0286v2, Figure 1 and p. 14:
"Plots of the (a) CQ and (b) CE capacity regions for a 1 → k universal qudit cloner with
k = 1, 2, 5, 10. The logarithms taken in the calculation of the entropic quantities are in base
d. Notice that for both dimensions 2 and 5 the classically-enchanced quantum capacity region is
convex and larger than that of a time-sharing protocol. Similarly, the entanglement-assisted
classical capacity region is convex and is larger than the time-sharing protocol for both
dimension 2 and 5." Time-sharing (p. 14) is the straight line "connecting the classical and
quantum capacity of the channel" (CQ) and "connecting the channel's rate of sending purely
classical data and classical data assisted by consumption of a dit of entanglement per channel
use" (CE).

Correction (boundary): `Cl_{1→1}` is the identity channel, whose CQ and CE regions coincide with
their time-sharing regions, so `k = 1` is excluded. "Larger" is strict containment. The natural
logarithm is used; changing the base rescales both regions (and `log d`) by the same factor.
-/

namespace QuditUnruh

/-- **Figure 1 claim** (corrected: `k = 1` excluded). For `d ∈ {2, 5}` and `k ∈ {2, 5, 10}`,
the CQ and CE capacity regions of the `1 → k` universal qudit cloner strictly contain their
time-sharing regions. -/
theorem fig1_timeSharing (d k : ℕ) (hd : d = 2 ∨ d = 5) (hk : k = 2 ∨ k = 5 ∨ k = 10) :
    timeShareCQ (capCQ (clonerV d k)) ⊂ capCQ (clonerV d k) ∧
    timeShareCE d (capCE (clonerV d k)) ⊂ capCE (clonerV d k) := by sorry

end QuditUnruh
