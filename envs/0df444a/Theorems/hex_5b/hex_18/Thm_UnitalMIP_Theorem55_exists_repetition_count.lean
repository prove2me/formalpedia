-- Prove2me | Theorems.hex_5b.hex_18.Thm_UnitalMIP_Theorem55_exists_repetition_count
-- name    : UnitalMIP.Theorem55.exists_repetition_count
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-09T21:21:20.520534+00:00
-- url     : https://prove2.me/theorems/5b18c7f8-0fbc-58b3-8b98-9e8dc3b753ec
-- title:
--   A power of $r$ beats $\log r$: choosing the repetition count
-- statement:
--   For all real $C, S, \γ, \δ > 0$ there is an integer $r \ge 2$ with
--   $$\\frac{C\\,S\\,\\log r}{\\gamma^{17}\\,r^{1/4}} \\le \\delta .$$
--
--   Equivalently, any positive power of $r$ eventually dominates $\\log r$: the ratio $\\log r / r^{1/4}$ tends to $0$, so a large enough repetition count makes the loss term smaller than any prescribed $\\delta$. This is the parameter choice used in the proof of Theorem 5.5 of Dong--Jiang--Qin--Yao--Zhou (*A Dichotomy for MIP* in the Presence of Unital Noise*, arXiv:2609.39318), where the soundness error of the repeated game is driven below $\\delta$ at the cost of a factor polynomial in $r$.
-- source:
--   Dong, Jiang, Qin, Yao, Zhou, A Dichotomy for MIP* in the Presence of Unital Noise, arXiv:2609.39318, proof of Theorem 5.5 (pp. 73-74): the choice of r with C*S*log r/(gamma^17 * r^(1/4)) <= delta.

import Mathlib

open Filter
open scoped Topology

theorem UnitalMIP.Theorem55.exists_repetition_count (C S γ δ : ℝ) (hC : 0 < C) (hS : 0 < S)
    (hγ : 0 < γ) (hδ : 0 < δ) :
    ∃ r : ℕ, 2 ≤ r ∧
      C * S * Real.log r / (γ ^ 17 * (r : ℝ) ^ (1 / 4 : ℝ)) ≤ δ := by sorry
