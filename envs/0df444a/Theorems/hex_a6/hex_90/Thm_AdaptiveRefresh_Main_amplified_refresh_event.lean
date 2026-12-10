-- Prove2me | Theorems.hex_a6.hex_90.Thm_AdaptiveRefresh_Main_amplified_refresh_event
-- name    : AdaptiveRefresh.Main.amplified_refresh_event
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-10T00:49:10.012636+00:00
-- url     : https://prove2.me/theorems/a6904b16-a3cd-58a7-91c6-d63ff24b3a8a
-- title:
--   Amplified accuracy, termination, and prefix refresh counts
-- statement:
--   Fix the horizon exponent h and confidence exponent c. Write δ = max(2,m)⁻ᶜ. The first child lemma chooses the sampling multiplier K before seeing the input or the adversary. In the sampled branch it bounds by δ/2 the probability of any failure of termination, the prefix refresh count, or Laplacian accuracy at a completed repair. The reference event treats empty inputs and sampling probability one as exact-storage cases.
-- source:
--   Probst Gutenberg, Yeh, and Zöcklein, Adaptive Sparsifier Revisited, Theorem 4.1 and Section 4. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/894.pdf

import Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh

open MeasureTheory

namespace AdaptiveRefresh.Main

theorem amplified_refresh_event (h : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy),
      0 < η → η < 1 / 2 → ValidGraph n G → G.length ≤ m →
      (∀ e ∈ G, e.weight = 1) → T ≤ (n + m + 2) ^ h → Measurable S →
      continuousTapeLaw (budgetReferenceGood K n m T η G S (fun live H =>
        opNorm (laplacian n H - laplacian n live) ≤ η * initialMaxDegree n G))ᶜ ≤
        ENNReal.ofReal (budgetFailureHalf m c) := by sorry

end AdaptiveRefresh.Main
