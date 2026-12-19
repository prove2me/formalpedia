-- Prove2me | Theorems.hex_89.hex_e1.Thm_AutobidInapprox_nand_gadget_high_robust_approx
-- name    : AutobidInapprox.nand_gadget_high_robust_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:53:56.739972+00:00
-- url     : https://prove2.me/theorems/89e13ecc-2023-5c39-b86f-0acf94a05af6
-- title:
--   NAND gadget, robust high inputs: $p_1,p_2\in[\frac{1-\beta}2,\frac12]$ gives $(1-\beta)^3 m_o\le 1+3\epsilon$
-- statement:
--   This is a **robust** form of the first case of the NAND gadget (Lemma 3.8, case $m=m'=M$) for **approximate** autobidding equilibria (Definition 2.5, Remark 2.7). [The extended lemma](p2m:theorem/65db4e82-1263-5b3b-bc71-f3310b44907a) needs both input multipliers to be exactly $M$. Here they may be anywhere in $[(1-\beta)M,M]$, which is what approximate gadgets (e.g. the approximate label-assignment gadget, Lemma 3.6) produce as "True". This is needed to chain gadgets under Definition 2.5.
--
--   Let $I$ be an instance with multiplier cap $M$, let $\epsilon>0$, and let $o$ be the output autobidder of a NAND gadget (Table 2, $\eta=1$). That is, $o$ values four distinct items $i_1,i_2,i_3,i_4$ at
--
--   $$
--   v_{o,i_1}=v_{o,i_2}=\tfrac12+\epsilon,\qquad v_{o,i_3}=1,\qquad v_{o,i_4}=\frac1{2M},
--   $$
--
--   and on every other item $j$ either $x_{o,j}=0$ or $v_{o,j}=0$. Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium, and write $p_j$ for the highest bid of the autobidders other than $o$ on item $j$. Assume:
--
--   1. both inputs are approximately high: $\frac{1-\beta}2\le p_{i_1}\le\frac12$ and $\frac{1-\beta}2\le p_{i_2}\le\frac12$ (for inputs bidding $m/(2M)$, this means $m\in[(1-\beta)M,M]$);
--   2. the reserve $1+3\epsilon$ on $i_3$ is simulated approximately: $1+3\epsilon\le p_{i_3}\le\frac{1+3\epsilon}{(1-\beta)^2}$;
--   3. the reserve $\frac12$ on $i_4$ is simulated: $p_{i_4}\ge\frac12$.
--
--   If $\beta(3+3\epsilon)<\epsilon$ and $1+3\epsilon<(1-\beta)^4M$, then
--
--   $$
--   (1-\beta)^3\,m_o\le1+3\epsilon .
--   $$
--
--   **Formalization Note** The price $p_j$ is `I.highestOther m o j`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 3.8 (p. 13) and its proof in Section A.2 (pp. 27-28, case m = m' = M), Table 2; Lemma 3.7; Definition 2.5 and Remark 2.7 (robustness to approximate inputs)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **NAND gadget, first case, robust form, for approximate equilibria** (arXiv:2602.09110v1,
Lemma 3.8 and its proof, pp. 27-28, case `m = m' = M`; Table 2; Lemma 3.7; Definition 2.5 and
Remark 2.7). Let `o` be the output autobidder of a NAND gadget inside an instance `I` (`η = 1`):
`o` values items `i₁, i₂, i₃, i₄` at `1/2 + ε`, `1/2 + ε`, `1`, `1/(2M)`; on every other item `o`
wins nothing or has value `0`. Suppose that in a `β`-approximate autobidding equilibrium both
inputs are approximately high, so that the highest competing bids faced by `o` on `i₁` and `i₂`
lie in `[(1 − β)/2, 1/2]` (inputs bidding `m/(2M)` with `m ∈ [(1 − β) M, M]`), and that the
reserve prices of Table 2 are simulated approximately: the highest competing bid on `i₃` lies in
`[1 + 3ε, (1 + 3ε)/(1 − β)²]` and on `i₄` is at least `1/2`. If `β(3 + 3ε) < ε` and
`1 + 3ε < (1 − β)⁴ M`, then `(1 − β)³ m_o ≤ 1 + 3ε`. -/
theorem nand_gadget_high_robust_approx {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (ε β : ℝ) (o : N) (i₁ i₂ i₃ i₄ : S) (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄)
    (v1 : I.val o i₁ = 1 / 2 + ε) (v2 : I.val o i₂ = 1 / 2 + ε) (v3 : I.val o i₃ = 1)
    (v4 : I.val o i₄ = 1 / (2 * I.M))
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβε : β * (3 + 3 * ε) < ε) (hM : 1 + 3 * ε < (1 - β) ^ 4 * I.M)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x)
    (v0 : ∀ j, j ≠ i₁ → j ≠ i₂ → j ≠ i₃ → j ≠ i₄ → x o j = 0 ∨ I.val o j = 0)
    (hP1l : (1 - β) / 2 ≤ I.highestOther m o i₁) (hP1 : I.highestOther m o i₁ ≤ 1 / 2)
    (hP2l : (1 - β) / 2 ≤ I.highestOther m o i₂) (hP2 : I.highestOther m o i₂ ≤ 1 / 2)
    (hP3 : 1 + 3 * ε ≤ I.highestOther m o i₃)
    (hP3u : (1 - β) ^ 2 * I.highestOther m o i₃ ≤ 1 + 3 * ε)
    (hP4 : 1 / 2 ≤ I.highestOther m o i₄) :
    (1 - β) ^ 3 * m o ≤ 1 + 3 * ε := by
  sorry

end AutobidInapprox
