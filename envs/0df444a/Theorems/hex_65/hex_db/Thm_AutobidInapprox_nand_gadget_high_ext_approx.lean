-- Prove2me | Theorems.hex_65.hex_db.Thm_AutobidInapprox_nand_gadget_high_ext_approx
-- name    : AutobidInapprox.nand_gadget_high_ext_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:43:39.471174+00:00
-- url     : https://prove2.me/theorems/65db4e82-1263-5b3b-bc71-f3310b44907a
-- title:
--   NAND gadget (Lemma 3.8), both inputs $M$, extended form, under $\beta$-approximate equilibria: $(1-\beta)^3 m_o\le 1+3\epsilon$
-- statement:
--   This is an **extended form** of [the NAND lemma](p2m:theorem/daeb3fda-f015-5a36-964d-d1aa3507796d): the output $o$ is allowed to value items outside the gadget, provided it wins no part of them. This is exactly the situation when $o$ is in turn the input of another gadget (e.g. of a NOT gadget, to build an AND gadget), where $o$ values the downstream gadget's input item but never wins it (cf. Lemma 3.7, conservative extensions).
--
--   This is the first case of the NAND gadget (Lemma 3.8, case $m=m'=M$) for **approximate** autobidding equilibria (Definition 2.5, Remark 2.7). The reserve prices of Table 2 are simulated (Appendix B), and the resulting price ranges are hypotheses.
--
--   Let $I$ be an instance with multiplier cap $M$, let $\epsilon>0$, and let $o$ be the output autobidder of a NAND gadget (Table 2, $\eta=1$). That is, $o$ values four distinct items $i_1,i_2,i_3,i_4$ at
--
--   $$
--   v_{o,i_1}=v_{o,i_2}=\tfrac12+\epsilon,\qquad v_{o,i_3}=1,\qquad v_{o,i_4}=\frac1{2M},
--   $$
--
--   and, on every other item $j$, either $x_{o,j}=0$ or $v_{o,j}=0$: the output may value further items as long as it wins no part of them. Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium of $I$, and write $p_j$ for the highest bid of the autobidders other than $o$ on item $j$. Assume:
--
--   1. both input autobidders have multiplier $M$, so each bids $M\cdot\frac1{2M}=\frac12$ on its item and $p_{i_1}=p_{i_2}=\frac12$;
--   2. the reserve $1+3\epsilon$ on $i_3$ is simulated approximately: $1+3\epsilon\le p_{i_3}\le\frac{1+3\epsilon}{(1-\beta)^2}$;
--   3. the reserve $\frac12$ on $i_4$ is simulated: $p_{i_4}\ge\frac12$.
--
--   If $\beta(2+3\epsilon)<\epsilon$ and $1+3\epsilon<(1-\beta)^4M$, then
--
--   $$
--   (1-\beta)^3\,m_o\le1+3\epsilon .
--   $$
--
--   For $\beta=0$ this is the paper's conclusion $m_o\in[1,1+3\epsilon]$ when both inputs are $M$: NAND(True, True) = False. The companion case is the [NOT gadget with input $M$](p2m:theorem/d8da342a-d874-5f65-ae9f-0d45ea9dcb18).
--
--   **Formalization Note** The price $p_j$ is `I.highestOther m o j`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 3.8 (p. 13) and its proof in Section A.2 (pp. 27-28, case m = m' = M), Table 2; reserve prices simulated per Appendix B (Lemma B.1, footnote 13); Definition 2.5 and Remark 2.7; Lemma 3.7 (conservative extension)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **NAND gadget, first case, for approximate equilibria, extended form** (arXiv:2602.09110v1, Lemma 3.8 and its
proof, pp. 27-28, case `m = m' = M`; Table 2; Definition 2.5 and Remark 2.7). Let `o` be the
output autobidder of a NAND gadget inside an instance `I` (with `η = 1`): `o` values items
`i₁, i₂, i₃, i₄` at `1/2 + ε`, `1/2 + ε`, `1`, `1/(2M)`; on every other item `o`
wins nothing or has value `0` (so `o` may also be the input of another gadget, cf. Lemma 3.7). Suppose that
in a `β`-approximate autobidding equilibrium both input autobidders have multiplier `M`, so that
the highest competing bid faced by `o` on `i₁` and on `i₂` is `1/2`, and that the reserve prices of
Table 2 are simulated approximately: the highest competing bid on `i₃` lies in
`[1 + 3ε, (1 + 3ε)/(1 − β)²]` and on `i₄` is at least `1/2`. If `β(2 + 3ε) < ε` and
`1 + 3ε < (1 − β)⁴ M`, then the output multiplier satisfies `(1 − β)³ m_o ≤ 1 + 3ε`. -/
theorem nand_gadget_high_ext_approx {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (ε β : ℝ) (o : N) (i₁ i₂ i₃ i₄ : S) (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄)
    (v1 : I.val o i₁ = 1 / 2 + ε) (v2 : I.val o i₂ = 1 / 2 + ε) (v3 : I.val o i₃ = 1)
    (v4 : I.val o i₄ = 1 / (2 * I.M))
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβε : β * (2 + 3 * ε) < ε) (hM : 1 + 3 * ε < (1 - β) ^ 4 * I.M)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x)
    (v0 : ∀ j, j ≠ i₁ → j ≠ i₂ → j ≠ i₃ → j ≠ i₄ → x o j = 0 ∨ I.val o j = 0)
    (hP1 : I.highestOther m o i₁ = 1 / 2) (hP2 : I.highestOther m o i₂ = 1 / 2)
    (hP3 : 1 + 3 * ε ≤ I.highestOther m o i₃)
    (hP3u : (1 - β) ^ 2 * I.highestOther m o i₃ ≤ 1 + 3 * ε)
    (hP4 : 1 / 2 ≤ I.highestOther m o i₄) :
    (1 - β) ^ 3 * m o ≤ 1 + 3 * ε := by
  sorry

end AutobidInapprox
