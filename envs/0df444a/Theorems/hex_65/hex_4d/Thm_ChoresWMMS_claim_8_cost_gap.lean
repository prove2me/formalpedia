-- Prove2me | Theorems.hex_65.hex_4d.Thm_ChoresWMMS_claim_8_cost_gap
-- name    : ChoresWMMS.claim_8_cost_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:08:47.347488+00:00
-- url     : https://prove2.me/theorems/654d17d8-9052-5678-bdd5-d96cb2a9d3d5
-- title:
--   Claim 8 proof: $w_r-w_s=(2^d-1)w_s\ge(\log_2(w_r/w_s)-1)w_s$, not equality
-- statement:
--   This concerns the cost-gap equation in the proof of Claim 8 (Appendix B, p. 31). It is used to charge items labelled $\kappa$ against the increments $Z^2_j$.
--
--   The paper writes, for an item of cost $w_s$ matched to the same agent as an item of cost $w_{r_{j+1}}$,
--
--   $$
--   w_{r_{j+1}}-w_s=\Big(\log_2\frac{w_{r_{j+1}}}{w_s}-1\Big)\cdot w_s .
--   $$
--
--   In a canonical instance the two weights differ by a power of two, $w_{r_{j+1}}=2^d w_s$ with $d\in\mathbb N$. For $w_s>0$ and any such $d$:
--
--   1. the exact gap is
--   $$
--   w_{r_{j+1}}-w_s=(2^d-1)\,w_s ;
--   $$
--   2. it is at least $d\cdot w_s$;
--   3. in particular it is at least $\big(\log_2(w_{r_{j+1}}/w_s)-1\big)\,w_s$, so the inequality the paper needs from this step remains true.
--
--   However, the printed equality itself is false in general. For example, with $w_{r_{j+1}}=2$ and $w_s=1$ ($d=1$) the left side is $1$ and the right side is $0$.
--
--   **Formalization Note.** $w_r$ and $w_s$ are arbitrary reals with $w_s>0$ and $w_r=2^d w_s$, and $\log_2$ is `Real.logb 2`. The statement packages the three true facts together with the negation of the printed identity.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Appendix B, p. 31, proof of Claim 8: 'We have w_{r_{j+1}} - w_s = (log2(w_{r_{j+1}}/w_s) - 1) * w_s >= (s - (j+1)) * w_s'

import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace ChoresWMMS

theorem claim_8_cost_gap :
    (∀ (wr ws : ℝ) (d : ℕ), 0 < ws → wr = 2 ^ d * ws →
      wr - ws = (2 ^ d - 1) * ws ∧
      (d : ℝ) * ws ≤ wr - ws ∧
      (Real.logb 2 (wr / ws) - 1) * ws ≤ wr - ws) ∧
    ¬ (∀ (wr ws : ℝ) (d : ℕ), 0 < ws → wr = 2 ^ d * ws →
      wr - ws = (Real.logb 2 (wr / ws) - 1) * ws) := by sorry

end ChoresWMMS
