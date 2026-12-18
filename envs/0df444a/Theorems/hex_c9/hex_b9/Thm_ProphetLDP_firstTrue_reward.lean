-- Prove2me | Theorems.hex_c9.hex_b9.Thm_ProphetLDP_firstTrue_reward
-- name    : ProphetLDP.firstTrue_reward
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:25:14.918147+00:00
-- url     : https://prove2.me/theorems/c9b994a5-b4e6-5a3b-bbc3-9c5c7b66a0c7
-- title:
--   Expected reward of the first positive report under the optimal threshold mechanisms
-- statement:
--   For independent nonnegative values with finite means, let $W_i$ be the backward recursion (16), with terminal value zero. At position $i$ use the mechanism $R_{W_{i+1},\varepsilon}$ of (14), and stop at the first positive report, receiving zero if none occurs. For $\varepsilon\ge0$ this policy has expected reward
--   $$
--   \mathbb E[X_\tau]=W_1.
--   $$
--   This is the policy evaluation part of Theorem 4.4.
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, Theorem 4.4, p. 11, Eq. (16), https://arxiv.org/pdf/2606.21524v1#page=12

import Mathlib
import Definitions.hex_8a.hex_43.Def_ProphetLDP_IsLDP
import Definitions.hex_cb.hex_ef.Def_ProphetLDP_InClass
import Definitions.hex_a7.hex_02.Def_ProphetLDP_IsStoppingRule
import Definitions.hex_e1.hex_ef.Def_ProphetLDP_Wvec
import Definitions.hex_78.hex_e5.Def_ProphetLDP_Wseq

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open ProphetLDP

theorem ProphetLDP.firstTrue_reward (ε : ℝ) (hε : 0 ≤ ε) {n : ℕ} (F : Fin n → Measure ℝ≥0) (hF : InClass F) :
    let Qs : Fin n → Kernel ℝ≥0 Bool := fun i => R ε (F i) (Wseq ε F (i.val + 1))
    let τs : (Fin n → ℝ≥0 × Bool) → WithTop (Fin n) := firstTrue (fun i ω => (ω i).2)
    stopValue F Qs τs = Wseq ε F 0 := by sorry
