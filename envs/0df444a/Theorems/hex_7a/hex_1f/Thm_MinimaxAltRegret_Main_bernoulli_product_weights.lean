-- Prove2me | Theorems.hex_7a.hex_1f.Thm_MinimaxAltRegret_Main_bernoulli_product_weights
-- name    : MinimaxAltRegret.Main.bernoulli_product_weights
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:18:53.879341+00:00
-- url     : https://prove2.me/theorems/7a1fc36f-3222-4e1f-a1d6-0ff4e8059123
-- title:
--   Product Bernoulli weights: nonnegativity, unit mass and averaging out one coordinate
-- statement:
--   Let $\pi_0,\dots,\pi_{T-1}\in[0,1]$ and give each outcome vector $b\in\{0,1\}^T$ the product Bernoulli weight
--
--   $$w(b)=\prod_{t<T}\pi_t^{\,b_t}(1-\pi_t)^{1-b_t}.$$
--
--   Then (1) every weight is nonnegative; (2) the weights sum to one; (3) for every coordinate $s$ and every function $G$ of the outcome vector,
--
--   $$\sum_b w(b)\,G(b)=\sum_b w(b)\Bigl(\pi_s\,G(b^{s\to1})+(1-\pi_s)\,G(b^{s\to0})\Bigr),$$
--
--   where $b^{s\to c}$ is $b$ with coordinate $s$ replaced by $c$.
--
--   Property (3) expresses that the $s$-th Bernoulli variable is independent of all the others: averaging over it first does not change the expectation. It is the finite-sum form of the conditioning arguments used in the lower bounds of the paper, where all Bernoulli variables are sampled before play.
-- source:
--   Mengxiao Zhang, Minimax Alternating Regret for the Experts Problem and Online Convex Optimization, STOC 2027 submission #57 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/57.pdf, printed p. 17 (PDF p. 18), Eq. (30): independent sampling of the epoch losses before the interaction

import Mathlib
import Definitions.hex_56.hex_3d.Def_MinimaxAltRegret_Main_DiskConstruction

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main
theorem bernoulli_product_weights (T : ℕ) (π : Fin T → ℝ) (hπ : ∀ t, 0 ≤ π t ∧ π t ≤ 1) :
    (∀ b : Fin T → Bool, 0 ≤ ∏ t, (if b t then π t else 1 - π t)) ∧
    (∑ b : Fin T → Bool, ∏ t, (if b t then π t else 1 - π t)) = 1 ∧
    ∀ (s : Fin T) (G : (Fin T → Bool) → ℝ),
      ∑ b : Fin T → Bool, (∏ t, (if b t then π t else 1 - π t)) * G b =
      ∑ b : Fin T → Bool, (∏ t, (if b t then π t else 1 - π t)) *
        (π s * G (Function.update b s true) + (1 - π s) * G (Function.update b s false)) := by sorry
end MinimaxAltRegret.Main
