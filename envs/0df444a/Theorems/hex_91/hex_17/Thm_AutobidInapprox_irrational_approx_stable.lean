-- Prove2me | Theorems.hex_91.hex_17.Thm_AutobidInapprox_irrational_approx_stable
-- name    : AutobidInapprox.irrational_approx_stable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:34:39.368675+00:00
-- url     : https://prove2.me/theorems/9117a029-1c5b-56de-88e2-222ad7c97c38
-- title:
--   Approximate equilibria of the irrational instance satisfy $|m_0-(5+\sqrt5)/2|\le 50\beta$
-- statement:
--   Approximate equilibria of the irrational instance stay close to the irrational equilibrium.
--
--   Consider the autobidding instance with two value-maximizing bidders $A=0$, $B=1$ and three items, valuations
--
--   $$
--   v_A=(1,1,0),\qquad v_B=(0,2,1),
--   $$
--
--   pacing-multiplier cap $M=4$, zero reserves and zero signals. Its exact autobidding equilibrium is unique, with irrational multiplier $m_A=(5+\sqrt5)/2$ ([the irrational equilibrium](p2m:theorem/66cd8b96-a18e-5a5e-a3a0-0f9c48db46d8)).
--
--   Let $0<\beta\le 1/20$ and let $(m,x)$ be any $\beta$-approximate autobidding equilibrium of this instance, in the sense of the mission's approximate-equilibrium definition. That is:
--
--   1. $1\le m_i\le M$;
--   2. every allocation fraction lies in $[0,1]$ and each item is fully allocated;
--   3. an item is only allocated to bidders whose bid is within a factor $1-\beta$ of every other bid;
--   4. the return-on-spend constraint holds up to the factor $1-\beta$;
--   5. a bidder whose multiplier is below the cap $M$ is pacing-tight up to the factor $1+\beta$.
--
--   Then the multiplier of bidder $A$ is within $O(\beta)$ of the irrational value:
--
--   $$
--   \left|\,m_A-\frac{5+\sqrt5}{2}\,\right|\le 50\,\beta .
--   $$
--
--   This complements [the existence of rational $\beta$-approximate equilibria](p2m:theorem/2d7ad126-1b6d-5ab8-8cf9-410c99d15986). Exact equilibria of this instance are irrational, while $\beta$-approximate equilibria with rational multipliers exist for every $\beta>0$. By this theorem, all of them converge to the irrational point at rate $O(\beta)$. This is the reason the paper works with approximate equilibria (footnote 5).
--
--   **Formalization Note** The instance is written as the literal structure `⟨![![1, 1, 0], ![0, 2, 1]], 4, fun _ => 0, fun _ _ => 0⟩`, and the hypothesis is `Instance.IsApproxEquilibrium β m x` from the mission's approximate-equilibrium definition file.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, p. 9, footnote 5 and Definition 2.5 (approximate equilibrium); the concrete instance and the quantitative bound are ours

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Approximate equilibria stay close to the irrational exact one** (arXiv:2602.09110v1, p. 9:
footnote 5 and Definition 2.5). For the plain instance with values `v = ((1,1,0),(0,2,1))` and
`M = 4`, whose unique exact equilibrium has `m₀ = (5+√5)/2` (`irrational_equilibrium`), every
`β`-approximate autobidding equilibrium with `0 < β ≤ 1/20` satisfies
`|m₀ − (5+√5)/2| ≤ 50 β`. -/
theorem irrational_approx_stable (β : ℝ) (hβ0 : 0 < β) (hβ : β ≤ 1 / 20) (m : Fin 2 → ℝ)
    (x : Fin 2 → Fin 3 → ℝ)
    (h : (⟨![![1, 1, 0], ![0, 2, 1]], 4, fun _ => 0, fun _ _ => 0⟩ :
      Instance (Fin 2) (Fin 3)).IsApproxEquilibrium β m x) :
    |m 0 - (5 + √5) / 2| ≤ 50 * β := by
  sorry

end AutobidInapprox
