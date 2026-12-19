-- Prove2me | Theorems.hex_b7.hex_aa.Thm_AutobidInapprox_equilibrium_above_safe_exists
-- name    : AutobidInapprox.equilibrium_above_safe_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:46:10.078067+00:00
-- url     : https://prove2.me/theorems/b7aa4715-ceef-5eb0-b679-a0ed3a8663de
-- title:
--   Some autobidding equilibrium has all multipliers above the safe multipliers $m_{\mathrm{safe},i}$
-- statement:
--   Item 2 of Definition 4.7 (responsive learning sequences) requires every multiplier to stay above a *safe multiplier*. This result shows that some exact autobidding equilibrium always satisfies this requirement.
--
--   **Setting.** Consider $n$ autobidders and $k$ items sold in parallel second-price auctions without reserve prices. Values satisfy $v_{ij}\ge0$, and multipliers are capped at $M\ge1$. Following Definition 4.6, the interval $[1,\hat m]$ is *pacing dominated* for autobidder $i$ if some $m'\in(\hat m, M]$ has the following property: for all multipliers of the others in $[1,M]$, any item that $i$ could obtain with $m'$ it would also obtain with the multiplier $1$. For $0<\mu<1$, the safe multiplier is
--   $$
--   m_{\mathrm{safe},i} = (1-\mu)\,\sup\{\hat m \ge 1 : [1,\hat m] \text{ is pacing dominated for } i\},
--   $$
--   which is $0$ when no interval is pacing dominated.
--
--   **Statement.** There is an autobidding equilibrium $(\boldsymbol m,\boldsymbol x)$ (Definition 2.1) with
--   $$
--   m_i \ge m_{\mathrm{safe},i} \qquad\text{for every autobidder } i .
--   $$
--
--   **Role.** Combined with the fact that a repeated equilibrium satisfying Item 2 is a responsive learning sequence ([equilibrium_responsive](p2m:theorem/f2b392fb-3d71-5170-a6f0-22b4bd156a76)), this shows that $(\alpha,\beta,\mu)$-approximate responsive learning sequences exist for every instance. The search problem in Theorem 4.9 is therefore total. It strengthens [Proposition 2.4](p2m:theorem/209e0ad4-0046-5d74-99a7-4eaf84bfb471).
--
--   **Formalization Note.** The safe multiplier is `Instance.msafe μ i`. The instance is assumed `Valid` and `NoReserve`, and `0 < μ < 1`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definitions 2.1 (p. 8), 4.6 (p. 20), 4.7 Item 2 (p. 21), Proposition 2.4 (p. 8)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

namespace AutobidInapprox

/-- **Equilibria respecting the safe multipliers exist** (arXiv:2602.09110v1, Definitions 2.1, 4.6
and 4.7, pp. 8 and 20-21; Proposition 2.4). For an instance without reserve prices, with nonnegative
values and `M ≥ 1`, and for every `0 < μ < 1`, there is an autobidding equilibrium `(m, x)` whose
multipliers are at least the safe multipliers, `m_i ≥ m_{safe,i} = (1 − μ) sup{m̂ : [1, m̂] pacing
dominated}` for every autobidder `i`. -/
theorem equilibrium_above_safe_exists {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hV : I.Valid) (hNR : I.NoReserve) (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∃ (m : N → ℝ) (x : N → S → ℝ), I.IsEquilibrium m x ∧ ∀ i, I.msafe μ i ≤ m i := by
  sorry

end AutobidInapprox
