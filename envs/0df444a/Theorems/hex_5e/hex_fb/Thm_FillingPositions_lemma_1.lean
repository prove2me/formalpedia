-- Prove2me | Theorems.hex_5e.hex_fb.Thm_FillingPositions_lemma_1
-- name    : FillingPositions.lemma_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:28:39.788825+00:00
-- url     : https://prove2.me/theorems/5efb13d3-c383-535b-81fc-8e87ab10d76b
-- title:
--   Lemma 1 (corrected: the cutoff k̲ of π) — π is optimal under V_fill iff allocation shrinking is achievable
-- statement:
--   For $D>0$: the common lottery $\pi$ is optimal under $V_{\text{fill}}$ (feasible and maximizing utilization among feasible mechanisms) if and only if allocation shrinking is achievable, i.e. for every feasible allocation $a$ some allocation upgrade $a'$ of $a$ has a feasible allocation shrinking.
--
--   Differences from the source:
--   - correction: k̲ := min({k' : Σ_{k>k'} q_k ≤ 1 ≤ Σ_{k≥k'} q_k} ∪ {0}), which is always 0 → k̲ := the least element of that set if it is nonempty, else 0; reason: typo: the printed value would ignore the budget; the repaired π is the greedy lottery min{q_k, 1 − Q_k} of Corollary 1, which the proof of Lemma 1 (p. 46: π fills the highest positions maximally) describes; no case is excluded
--   - reading: allocation upgrade (an FOSD shift of a type's lottery), upgraded allocation shrinking, achievable → each type's lottery is replaced by a nonnegative, ex-post IR, mass-preserving, FOSD-dominating one; then every position is equalized; achievable = for every feasible a some such shrinking is feasible; reason: the notions are informal in print (pp. 44–45)
--   - encoding: types and positions on the grid {0, 1/(N−1), …, 1}, lotteries in Δ(X ∪ {∅}) → indices Fin N with 2 ≤ N, a i k = a(x_k; θ_i), sub-probability vectors (nonnegative, total ≤ 1); reason: Lean convention; every instance of the model is covered
-- source:
--   Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Lemma 1, p. 45

import Mathlib
import Definitions.hex_da.hex_4f.Def_FillingPositions_Model
import Definitions.hex_f7.hex_c9.Def_FillingPositions_Shrinking

namespace FillingPositions

/-- **Lemma 1** (Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Lemma 1, p. 45). The common lottery `π` is optimal under `V_fill` if and
only if allocation shrinking is achievable.

**Formalization Note.**
* No convexity hypothesis (the lemma has none).
* `π` is `piLottery` with the cutoff `k̲` repaired (the printed `min(… ∪ {0})` is always `0`):
  `k̲` is the least element of the printed set if it is nonempty, else `0`; this makes `π` the
  greedy lottery `min{q_k, 1 − Q_k}` of Corollary 1.
* "Optimal under `V_fill`": the mechanism of `π` is feasible and maximizes `V_fill` over all
  feasible mechanisms.
* Allocation upgrade, shrinking and achievability are the readings of `IsUpgradeOf`, `shrink`
  and `ShrinkingAchievable` (FOSD, mass-preserving, ex-post IR upgrade of each type; equalizing
  chances at every position; some upgraded shrinking of every feasible allocation is feasible). -/
theorem lemma_1 {N : ℕ} (hN : 2 ≤ N) (f g : Fin N → ℝ) (hf : IsFullSupportPMF f) (hg : IsPMF g)
    (D : ℝ) (hD : 0 < D) :
    IsOptimal Vfill f g D (commonLotteryOf (piLottery f g D)) ↔ ShrinkingAchievable f g D := by sorry

end FillingPositions
