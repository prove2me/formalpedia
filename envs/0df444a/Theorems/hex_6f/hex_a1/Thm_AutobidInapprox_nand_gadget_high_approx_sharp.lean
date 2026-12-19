-- Prove2me | Theorems.hex_6f.hex_a1.Thm_AutobidInapprox_nand_gadget_high_approx_sharp
-- name    : AutobidInapprox.nand_gadget_high_approx_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:34:43.618488+00:00
-- url     : https://prove2.me/theorems/6fa1ced7-d857-5baf-9d6e-33da075232f7
-- title:
--   Sharpness: the approximate NAND gadget fails at $\beta=\epsilon/(2+3\epsilon)$
-- statement:
--   Remark 2.7 asserts that the reduction of Section 3 carries over to $\beta$-approximate equilibria (Definition 2.5). For the NAND gadget (Lemma 3.8, case $m=m'=M$), the [approximate version](p2m:theorem/daeb3fda-f015-5a36-964d-d1aa3507796d) needs the slack condition
--
--   $$
--   \beta(2+3\epsilon)<\epsilon .
--   $$
--
--   This theorem shows that the condition is **sharp**. At $\beta=\dfrac{\epsilon}{2+3\epsilon}$ the NAND gadget fails: both inputs are high, but the output is high too.
--
--   Let $\epsilon>0$, put $\beta=\epsilon/(2+3\epsilon)$, and let $M$ satisfy $1+3\epsilon<(1-\beta)^4M$. Take five autobidders, four items and multiplier cap $M$, with valuations
--
--   | | item 0 | item 1 | item 2 | item 3 |
--   |---|---|---|---|---|
--   | output $o$ (autobidder 0) | $\tfrac12+\epsilon$ | $\tfrac12+\epsilon$ | $1$ | $\tfrac1{2M}$ |
--   | input 1 (autobidder 1) | $\tfrac1{2M}$ | $0$ | $0$ | $0$ |
--   | input 2 (autobidder 2) | $0$ | $\tfrac1{2M}$ | $0$ | $0$ |
--   | reserve bidder (autobidder 3) | $0$ | $0$ | $1+3\epsilon$ | $0$ |
--   | reserve bidder (autobidder 4) | $0$ | $0$ | $0$ | $\tfrac12$ |
--
--   There is a $\beta$-approximate autobidding equilibrium $(m,x)$ of this instance such that:
--
--   1. all price hypotheses of the approximate NAND lemma hold for $o$: $p_0=p_1=\tfrac12$ (both inputs at $M$), $1+3\epsilon\le p_2\le\frac{1+3\epsilon}{(1-\beta)^2}$, and $p_3\ge\tfrac12$;
--   2. yet $(1-\beta)^3m_o>1+3\epsilon$. In fact $m_o=M$.
--
--   In the equilibrium, $o$ wins items 0, 1 and 2, and its approximate RoS constraint is tight:
--
--   $$
--   (1-\beta)(2+3\epsilon)=2+2\epsilon .
--   $$
--
--   This complements the [sharpness of the NOT gadget](p2m:theorem/1d59f538-f732-5e7d-bb5b-5570312a6557), whose threshold is $\beta=\epsilon/(2+2\epsilon)$.
--
--   **Formalization Note** The reserve prices of Table 2 are supplied by two fixed bidders. This suffices because the approximate NAND lemma is stated in terms of the prices faced by $o$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 3.8 (p. 13) and its proof (pp. 27-28, case m = m' = M), Table 2; Definition 2.5 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Sharpness of the slack condition in the approximate NAND gadget** (arXiv:2602.09110v1,
Lemma 3.8 and its proof, pp. 27-28, case `m = m' = M`; Table 2; Definition 2.5 and Remark 2.7). The
hypothesis `β(2 + 3ε) < ε` of the approximate NAND lemma cannot be weakened to `≤`: for
`β = ε/(2 + 3ε)` and every `M` with `1 + 3ε < (1 − β)⁴ M`, there is an instance with a NAND gadget
(output `0` valuing items `0, 1, 2, 3` at `1/2 + ε`, `1/2 + ε`, `1`, `1/(2M)`) and a `β`-approximate
autobidding equilibrium in which the prices faced by the output are `p₀ = p₁ = 1/2` (both inputs at
`M`), `p₂ ∈ [1 + 3ε, (1 + 3ε)/(1 − β)²]` and `p₃ ≥ 1/2`, yet `(1 − β)³ m₀ > 1 + 3ε`. -/
theorem nand_gadget_high_approx_sharp (ε M : ℝ) (hε : 0 < ε)
    (hM : 1 + 3 * ε < (1 - ε / (2 + 3 * ε)) ^ 4 * M) :
    ∃ (I : Instance (Fin 5) (Fin 4)) (m : Fin 5 → ℝ) (x : Fin 5 → Fin 4 → ℝ),
      I.M = M ∧ I.val 0 0 = 1 / 2 + ε ∧ I.val 0 1 = 1 / 2 + ε ∧ I.val 0 2 = 1 ∧
      I.val 0 3 = 1 / (2 * I.M) ∧
      I.IsApproxEquilibrium (ε / (2 + 3 * ε)) m x ∧
      I.highestOther m 0 0 = 1 / 2 ∧ I.highestOther m 0 1 = 1 / 2 ∧
      1 + 3 * ε ≤ I.highestOther m 0 2 ∧
      (1 - ε / (2 + 3 * ε)) ^ 2 * I.highestOther m 0 2 ≤ 1 + 3 * ε ∧
      1 / 2 ≤ I.highestOther m 0 3 ∧ 1 + 3 * ε < (1 - ε / (2 + 3 * ε)) ^ 3 * m 0 := by
  sorry

end AutobidInapprox
