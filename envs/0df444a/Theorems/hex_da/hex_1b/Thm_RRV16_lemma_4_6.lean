-- Prove2me | Theorems.hex_da.hex_1b.Thm_RRV16_lemma_4_6
-- name    : RRV16.lemma_4_6
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-08T18:27:11.695483+00:00
-- url     : https://prove2.me/theorems/da1b8477-5f3d-5f7d-8656-290ab00c3471
-- title:
--   Lemma 4.6 — Conditional mean privacy loss
-- statement:
--   At any fixed history, the expected one-round log-likelihood ratio under either world is at most $\varepsilon(e^\varepsilon-1)/2$, where $\varepsilon$ is the pure-DP parameter selected for that history.
-- source:
--   Rogers, Roth, Ullman and Vadhan, arXiv:1605.08294v3, §4, Lemma 4.6, following Equation (5). https://arxiv.org/pdf/1605.08294

import Definitions.hex_43.hex_83.Def_RRV16_Interaction

namespace RRV16

theorem lemma_4_6 {Y : Type} (G : PureGame Y) (b : Bool) (h : List Y) :
    (∑' y, ((G.law b h) y).toReal *
      Real.log (((G.law b h) y).toReal / ((G.law (!b) h) y).toReal)) ≤
      G.eps h * (Real.exp (G.eps h) - 1) / 2 := by sorry

end RRV16
