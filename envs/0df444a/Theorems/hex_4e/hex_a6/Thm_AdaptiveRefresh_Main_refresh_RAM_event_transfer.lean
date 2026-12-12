-- Prove2me | Theorems.hex_4e.hex_a6.Thm_AdaptiveRefresh_Main_refresh_RAM_event_transfer
-- name    : AdaptiveRefresh.Main.refresh_RAM_event_transfer
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-10T00:49:12.769175+00:00
-- url     : https://prove2.me/theorems/4ea620c8-4cb1-5f12-a343-33238f15934b
-- title:
--   Transfer of refresh events and work bounds to an online RAM
-- statement:
--   The second child lemma chooses one RAM program and one set of resource bounds for h, c, and K. It transfers a predicate on live graphs and outputs from the reference process to the RAM program, with at most δ/2 additional failure probability. The predicate must hold for exact outputs and be invariant under reordering either edge list. This child carries the implementation, support, size, initialization, and prefix work obligations, including the exact-storage cases.
-- source:
--   Probst Gutenberg, Yeh, and Zöcklein, Adaptive Sparsifier Revisited, Theorem 4.1 and Section 4. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/894.pdf

import Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh

open MeasureTheory

namespace AdaptiveRefresh.Main

theorem refresh_RAM_event_transfer (h : ℕ) (c : ℝ) (hc : 0 < c) (K : ℕ) (hK : 1 ≤ K) :
    ∃ (L : ℕ) (P : OnlineProgram) (B : ResourceBounds),
      1 ≤ L ∧ PositiveBounds B ∧ B.sizeConstant = (10 ^ 4 : ℝ) * L ∧
      B.sizeLogExponent = 2 ∧ B.sizeAccuracyExponent = 2 ∧ ∀ (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy),
      0 < η → η < 1 / 2 → ValidGraph n G → G.length ≤ m →
      (∀ e ∈ G, e.weight = 1) → T ≤ (n + m + 2) ^ h → Measurable S →
      ∃ S' : Strategy, Measurable S' ∧ ∀ Q : Graph → Graph → Prop,
        (∀ live H, H.Perm live → Q live H) →
        (∀ live live' H H', live.Perm live' → H.Perm H' → Q live H → Q live' H') →
        continuousTapeLaw (Successful P B n m 0 T η G true S Q)ᶜ ≤
          continuousTapeLaw (budgetReferenceGood K n m T η G S' Q)ᶜ +
            ENNReal.ofReal (budgetFailureHalf m c) := by sorry

end AdaptiveRefresh.Main
