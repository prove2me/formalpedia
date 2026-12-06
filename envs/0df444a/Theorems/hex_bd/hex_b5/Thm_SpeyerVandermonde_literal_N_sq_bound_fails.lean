-- Prove2me | Theorems.hex_bd.hex_b5.Thm_SpeyerVandermonde_literal_N_sq_bound_fails
-- name    : SpeyerVandermonde.literal_N_sq_bound_fails
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-06T02:08:20.379264+00:00
-- url     : https://prove2.me/theorems/bdb515a1-730b-5167-8b1f-31858f1ef696
-- title:
--   The literal bound $v_p(\det(j^i))\ge N^2/(2p)$ fails for $p=5$, $N=10$
-- statement:
--   For the $10\times10$ matrix $V_{10}=\big(j^{\,i}\big)_{0\le i,j<10}$,
--   $$
--   v_5\big(\det V_{10}\big)\;<\;\frac{10^2}{2\cdot 5}=10 .
--   $$
--   In fact $\det V_{10}=\prod_{k<10}k!$ and $v_5(\det V_{10})=\sum_{k<10}v_5(k!)=5$.
--
--   So the sentence "p divides the Vandermonde determinant at least $N^2/(2p)$ times" from example (1) of **David Speyer** on the GRH Polymath Zulip ([link](https://rh-polymath.zulipchat.com/#narrow/channel/658554-Extensions-of-the-proof/topic/Formalizing.20Vandermonde-style.20arguments/near/643880535)) holds only asymptotically; the exact bound is `SpeyerVandermonde.padicVal_det_ge`.
-- source:
--   David Speyer, GRH Polymath Zulip, channel 'Extensions of the proof', topic 'Formalizing Vandermonde-style arguments', message 643880535, example (1), Dec 2026. https://rh-polymath.zulipchat.com/#narrow/channel/658554-Extensions-of-the-proof/topic/Formalizing.20Vandermonde-style.20arguments/near/643880535

import Mathlib

theorem SpeyerVandermonde.literal_N_sq_bound_fails :
    (padicValInt 5 (Matrix.of fun i j : Fin 10 => ((j : ℤ) ^ (i : ℕ))).det : ℚ) <
      (10 : ℚ) * 10 / (2 * 5) := by sorry
