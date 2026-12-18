-- Prove2me | Theorems.hex_5c.hex_8c.Thm_AutobidInapprox_claim_2_3
-- name    : AutobidInapprox.claim_2_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:50:37.119725+00:00
-- url     : https://prove2.me/theorems/5c8cb0a6-83c3-51cc-9c91-d6575fe446fe
-- title:
--   Claim 2.3 — scale invariance of autobidding equilibria
-- statement:
--   Let $I$ be a plain autobidding instance (no reserve prices, nonnegative values, $M\ge1$) and let $I'$ be obtained by multiplying every value by $\eta>0$. Then $(m,x)$ is an autobidding equilibrium of $I$ if and only if it is an autobidding equilibrium of $I'$.
--
--   Differences from the source: none.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Claim 2.3, p. 8 (PDF 10)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Claim 2.3 (Scale invariance)** (arXiv:2602.09110v1, p. 8). If `I'` is obtained from a plain
instance `I` by rescaling each value by `η > 0`, then `(m, x)` is an autobidding equilibrium of `I`
if and only if it is an autobidding equilibrium of `I'`. -/
theorem claim_2_3 {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (hI : I.Valid)
    (h0 : I.NoReserve) (η : ℝ) (hη : 0 < η) (m : N → ℝ) (x : N → S → ℝ) :
    I.IsEquilibrium m x ↔ (I.scale η).IsEquilibrium m x := by sorry

end AutobidInapprox
