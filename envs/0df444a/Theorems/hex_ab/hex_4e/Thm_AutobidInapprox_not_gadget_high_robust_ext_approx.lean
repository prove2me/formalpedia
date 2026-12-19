-- Prove2me | Theorems.hex_ab.hex_4e.Thm_AutobidInapprox_not_gadget_high_robust_ext_approx
-- name    : AutobidInapprox.not_gadget_high_robust_ext_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:13:39.697181+00:00
-- url     : https://prove2.me/theorems/ab4e7607-121c-5d12-97d6-d28e1fbe2034
-- title:
--   NOT gadget, robust high input, extended form: $p_1\in[1-\beta,1]$ gives $(1-\beta)^3 m_o\le 1+2\epsilon$ (extended form)
-- statement:
--   This is an **extended form** of [the NOT lemma](p2m:theorem/dc63aa16-ef79-503a-8797-d17ae30a421f). The output $o$ is allowed to value items outside the gadget, provided it wins no part of them. This is the situation when $o$ in turn bids in another gadget: for example, the output $m_{e,\sigma}$ of an AND gadget bids on the edge item of Table 4, which the edge autobidder always wins (cf. Lemma 3.7, conservative extensions).
--
--   This is a **robust** form of the first case of the NOT gadget (Lemma 3.9, case $m=M$) for **approximate** autobidding equilibria (Definition 2.5, Remark 2.7). In [the exact-input version](p2m:theorem/d8da342a-d874-5f65-ae9f-0d45ea9dcb18) the input multiplier is exactly $M$. Here it may be anywhere in $[(1-\beta)M,M]$, which is what an approximate gadget, e.g. the [approximate NAND gadget](p2m:theorem/39c356ac-64a0-5048-9f8c-611765014bb2), produces as a "True" output. This is the step needed to chain gadgets (NAND followed by NOT gives AND) under Definition 2.5.
--
--   Let $I$ be an instance with multiplier cap $M$, let $\epsilon>0$, and let $o$ be the output autobidder of a NOT gadget (Table 3, with $\eta=1$). That is, $o$ values three distinct items $i_1,i_2,i_3$ at
--
--   $$
--   v_{o,i_1}=1+\epsilon,\qquad v_{o,i_2}=1,\qquad v_{o,i_3}=\frac1M,
--   $$
--
--   and, on every other item $j$, either $x_{o,j}=0$ or $v_{o,j}=0$: the output may value further items as long as it wins no part of them. Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium of $I$, and write $p_j$ for the highest bid of the autobidders other than $o$ on item $j$. Assume:
--
--   1. the price on the input item satisfies $1-\beta\le p_{i_1}\le1$ (for an input bidding $m/M$ on $i_1$ this means $m\in[(1-\beta)M,M]$);
--   2. the reserve price $1+2\epsilon$ on $i_2$ is simulated approximately: $1+2\epsilon\le p_{i_2}\le\frac{1+2\epsilon}{(1-\beta)^2}$;
--   3. the reserve price $1$ on $i_3$ is simulated: $p_{i_3}\ge1$.
--
--   If $\beta(3+2\epsilon)<\epsilon$ and $1+2\epsilon<(1-\beta)^4M$, then the output multiplier satisfies
--
--   $$
--   (1-\beta)^3\,m_o\le1+2\epsilon .
--   $$
--
--   **Formalization Note** The price $p_j$ is `I.highestOther m o j`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 3.9 (p. 14) and its proof in Section A.2 (p. 28, case m = M), Table 3; Definition 2.5 and Remark 2.7 (robustness to approximate inputs); Lemma 3.7 (conservative extension)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **NOT gadget, first case, robust form, for approximate equilibria, extended form** (arXiv:2602.09110v1,
Lemma 3.9 and its proof, p. 28, case `m = M`; Table 3; Definition 2.5 and Remark 2.7). Let `o` be the
output autobidder of a NOT gadget inside an instance `I` (with `η = 1`): `o` values items
`i₁, i₂, i₃` at `1 + ε`, `1`, `1/M` and on every other item `o`
wins nothing or has value `0` (so `o` may also be an input of another gadget, e.g. bid on an edge
item, cf. Lemma 3.7). Suppose that in a `β`-approximate
autobidding equilibrium the highest competing bid faced by `o` on `i₁` lies in `[1 − β, 1]` (as
happens when the input multiplier lies in `[(1 − β) M, M]`, e.g. when the input is the output of an
approximate NAND gadget), the highest competing bid on `i₂` lies in `[1 + 2ε, (1 + 2ε)/(1 − β)²]`,
and on `i₃` is at least `1`. If `β(3 + 2ε) < ε` and `1 + 2ε < (1 − β)⁴ M`, then the output
multiplier satisfies `(1 − β)³ m_o ≤ 1 + 2ε`. -/
theorem not_gadget_high_robust_ext_approx {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (ε β : ℝ) (o : N) (i₁ i₂ i₃ : S) (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (v1 : I.val o i₁ = 1 + ε) (v2 : I.val o i₂ = 1) (v3 : I.val o i₃ = 1 / I.M)
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβε : β * (3 + 2 * ε) < ε) (hM : 1 + 2 * ε < (1 - β) ^ 4 * I.M)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x)
    (v0 : ∀ j, j ≠ i₁ → j ≠ i₂ → j ≠ i₃ → x o j = 0 ∨ I.val o j = 0)
    (hP1 : 1 - β ≤ I.highestOther m o i₁) (hP1u : I.highestOther m o i₁ ≤ 1)
    (hP2 : 1 + 2 * ε ≤ I.highestOther m o i₂)
    (hP2u : (1 - β) ^ 2 * I.highestOther m o i₂ ≤ 1 + 2 * ε)
    (hP3 : 1 ≤ I.highestOther m o i₃) :
    (1 - β) ^ 3 * m o ≤ 1 + 2 * ε := by
  sorry

end AutobidInapprox
