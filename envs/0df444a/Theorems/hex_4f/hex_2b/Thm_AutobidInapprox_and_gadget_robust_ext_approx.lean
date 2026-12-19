-- Prove2me | Theorems.hex_4f.hex_2b.Thm_AutobidInapprox_and_gadget_robust_ext_approx
-- name    : AutobidInapprox.and_gadget_robust_ext_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:17:04.981484+00:00
-- url     : https://prove2.me/theorems/4f2b266a-9708-59e2-94c5-1db9e11d2c42
-- title:
--   Robust AND gadget, extended form (output may bid on items it never wins), for $\beta$-approximate equilibria
-- statement:
--   This is a **robust and extended** form of the [AND gadget](p2m:theorem/6985f757-54c5-5c71-baeb-c20d9c401f7b) of Section 3.2 (equation (6): "first employing the construction of Lemma 3.8 ... and then Lemma 3.9") for **approximate** autobidding equilibria (Definition 2.5, Remark 2.7). A "True" input only has to satisfy $m\ge(1-\beta)M$ instead of $m=M$, which is what approximate upstream gadgets (e.g. the approximate label-assignment gadget of Lemma 3.6) deliver. Since the output satisfies the same bound, AND gadgets of this form can be chained. The reserve prices of Tables 2 and 3 are simulated by embedded Li–Tang gadgets (Appendix B, Lemma B.1).
--
--   Let $I$ be an instance with multiplier cap $M$, and let $\varepsilon,\delta>0$. The instance contains:
--
--   1. **A NAND gadget** (Table 2, $\eta=1$) on pairwise distinct items $k_1,k_2,k_3,k_4$:
--      - input autobidders $a$ and $b$ value $k_1$, resp. $k_2$, at $1/(2M)$;
--      - the output autobidder $c\neq a,b$ values $k_1,k_2,k_3,k_4$ at $\tfrac12+\varepsilon$, $\tfrac12+\varepsilon$, $1$ and $1/(2M)$.
--
--      Apart from $a$ and $c$, nobody values $k_1$; apart from $b$ and $c$, nobody values $k_2$.
--   2. **A NOT gadget** (Table 3, $\eta=1$) on pairwise distinct items $i_1,i_2,i_3$:
--      - its input is $c$, which values $i_1$ at $1/M$ and nothing outside $\{k_1,\dots,k_4,i_1\}$;
--      - its output $o\neq c$ values $i_1,i_2,i_3$ at $1+\delta$, $1$ and $1/M$; on every other item $j$, either $x_{o,j}=0$ or $v_{o,j}=0$. So $o$ may in turn bid on items it never wins, such as the edge item of Table 4 (cf. Lemma 3.7).
--
--      Apart from $c$ and $o$, nobody values $i_1$.
--   3. **Four reserve gadgets** of the form of Table 6, each with its own two auxiliary autobidders and two auxiliary items, simulating:
--      - reserve $1+3\varepsilon$ on $k_3$ and reserve $\tfrac12$ on $k_4$, where apart from the gadget's autobidders only $c$ values the target;
--      - reserve $1+2\delta$ on $i_2$ and reserve $1$ on $i_3$, where apart from the gadget's autobidders only $o$ values the target.
--
--      A reserve gadget with value $r$ consists of $A$ valuing its items $(j_1,j_2,t)$ at $(0,2r,r)$ and $B$ valuing them at $(r/2,r,r/2)$. Both value everything else at $0$, and nobody else values $j_1,j_2$.
--
--   Assume
--
--   $$
--   0\le\beta<\tfrac16,\quad 2<(1-\beta)M,\quad \beta(3+3\varepsilon)<\varepsilon,\quad \beta(3+2\delta)<\delta,\quad 1+3\varepsilon<(1-\beta)^4M,\quad 1+2\delta<(1-\beta)^4M,
--   $$
--
--   $$
--   1+3\varepsilon\le(1-\beta)^3(1+\delta),
--   $$
--
--   and the four conditions
--
--   $$
--   (1+\beta)\Big(\tfrac{1+\varepsilon}{2M}+\tfrac12\Big)<1+2\varepsilon,\qquad (1+\beta)\Big(\tfrac{1+\varepsilon}{2M}+\tfrac12+\tfrac{1+3\varepsilon}{(1-\beta)^2}\Big)<2+2\varepsilon,
--   $$
--
--   $$
--   (1+\beta)\tfrac{1+\delta}{M}<1+\delta,\qquad (1+\beta)\Big(\tfrac{1+\delta}{M}+\tfrac{1+2\delta}{(1-\beta)^2}\Big)<2+\delta.
--   $$
--
--   Then in every $\beta$-approximate autobidding equilibrium with multipliers $m$:
--
--   1. if $m_a\ge(1-\beta)M$ and $m_b\ge(1-\beta)M$ (True ∧ True), then $m_o\ge(1-\beta)M$ (True);
--   2. if $m_a\le1+\varepsilon$ or $m_b\le1+\varepsilon$, then $(1-\beta)^3m_o\le1+2\delta$ (False).
--
--   For $\beta=0$ and $\delta=3\varepsilon$ this is the paper's (6), $m_{e,\sigma}\in\{M\}$ or $[1,1+6\varepsilon]$. It is built from the [robust NAND lemma](p2m:theorem/89e13ecc-2023-5c39-b86f-0acf94a05af6), the [extended NAND lemma for a low input](p2m:theorem/e19447d0-7c47-5a6d-b334-649975f400f6), the [robust NOT lemma, extended form](p2m:theorem/ab4e7607-121c-5d12-97d6-d28e1fbe2034), the [NOT lemma for a low input, extended form](p2m:theorem/39177d68-09f8-5280-bd85-173d58ef1eda) and the [simulated reserve price](p2m:theorem/9cf7045a-4fac-53fa-b58d-22f01b368636).
--
--   **Formalization Note** The value $1/(2M)$ for the inputs and $1/M$ for $c$ on $i_1$ is the scaling of Tables 2 and 3 with $\eta=1$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 3.2 'AND gadget', equation (6) (p. 14), combining Lemma 3.8 (Table 2) and Lemma 3.9 (Table 3); Lemma 3.7; reserve prices simulated by Appendix B, Lemma B.1, Table 6; Definition 2.5 and Remark 2.7

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **AND gadget for approximate equilibria, robust and extended form** (arXiv:2602.09110v1, Section 3.2 "AND gadget":
a NAND gadget, Lemma 3.8 / Table 2, followed by a NOT gadget, Lemma 3.9 / Table 3; reserve prices
simulated by Appendix B, Lemma B.1; Lemma 3.7; Definition 2.5 and Remark 2.7). The NAND gadget
has inputs `a, b` and output `c`; the NOT gadget has input `c` and output `o`; four embedded
Li–Tang gadgets simulate the reserves `1 + 3ε` (on `k₃`), `1/2` (on `k₄`), `1 + 2δ` (on `i₂`)
and `1` (on `i₃`). Then in every `β`-approximate equilibrium: if `m_a, m_b ≥ (1 − β) M` then
`m_o ≥ (1 − β) M`; if `m_a ≤ 1 + ε` or `m_b ≤ 1 + ε` then `(1 − β)³ m_o ≤ 1 + 2δ`. The output `o` may value items
outside its gadget as long as it wins no part of them (e.g. the edge item of Table 4, cf. Lemma 3.7). -/

theorem and_gadget_robust_ext_approx {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (ε δ β : ℝ)
    (a b c o A₃ B₃ A₄ B₄ A₆ B₆ A₇ B₇ : N)
    (k₁ k₂ k₃ k₄ i₁ i₂ i₃ j₃₁ j₃₂ j₄₁ j₄₂ j₆₁ j₆₂ j₇₁ j₇₂ : S)
    (hca : c ≠ a) (hcb : c ≠ b) (hoc : o ≠ c)
    (hk12 : k₁ ≠ k₂) (hk13 : k₁ ≠ k₃) (hk14 : k₁ ≠ k₄) (hk23 : k₂ ≠ k₃) (hk24 : k₂ ≠ k₄)
    (hk34 : k₃ ≠ k₄) (hi12 : i₁ ≠ i₂) (hi13 : i₁ ≠ i₃) (hi23 : i₂ ≠ i₃)
    -- the NAND gadget (inputs a, b; output c)
    (va : I.val a k₁ = 1 / (2 * I.M)) (ua₁ : ∀ i, i ≠ a → i ≠ c → I.val i k₁ = 0)
    (vb : I.val b k₂ = 1 / (2 * I.M)) (ub₂ : ∀ i, i ≠ b → i ≠ c → I.val i k₂ = 0)
    (vc1 : I.val c k₁ = 1 / 2 + ε) (vc2 : I.val c k₂ = 1 / 2 + ε) (vc3 : I.val c k₃ = 1)
    (vc4 : I.val c k₄ = 1 / (2 * I.M))
    -- the NOT gadget (input c; output o)
    (vci : I.val c i₁ = 1 / I.M) (ui₁ : ∀ i, i ≠ c → i ≠ o → I.val i i₁ = 0)
    (vc0 : ∀ j, j ≠ k₁ → j ≠ k₂ → j ≠ k₃ → j ≠ k₄ → j ≠ i₁ → I.val c j = 0)
    (vo1 : I.val o i₁ = 1 + δ) (vo2 : I.val o i₂ = 1) (vo3 : I.val o i₃ = 1 / I.M)
    -- reserve gadget on k₃ (reserve value 1 + 3ε) for the NAND gadget
    (hA₃B₃ : A₃ ≠ B₃) (hcA₃ : c ≠ A₃) (hcB₃ : c ≠ B₃)
    (g3a : j₃₁ ≠ j₃₂) (g3b : j₃₁ ≠ k₃) (g3c : j₃₂ ≠ k₃)
    (vA₃1 : I.val A₃ j₃₁ = 0) (vA₃2 : I.val A₃ j₃₂ = 2 * (1 + 3 * ε)) (vA₃t : I.val A₃ k₃ = 1 + 3 * ε)
    (vB₃1 : I.val B₃ j₃₁ = (1 + 3 * ε) / 2) (vB₃2 : I.val B₃ j₃₂ = 1 + 3 * ε) (vB₃t : I.val B₃ k₃ = (1 + 3 * ε) / 2)
    (vA₃0 : ∀ j, j ≠ j₃₁ → j ≠ j₃₂ → j ≠ k₃ → I.val A₃ j = 0)
    (vB₃0 : ∀ j, j ≠ j₃₁ → j ≠ j₃₂ → j ≠ k₃ → I.val B₃ j = 0)
    (w31 : ∀ i, i ≠ A₃ → i ≠ B₃ → I.val i j₃₁ = 0) (w32 : ∀ i, i ≠ A₃ → i ≠ B₃ → I.val i j₃₂ = 0)
    (u3 : ∀ i, i ≠ A₃ → i ≠ B₃ → i ≠ c → I.val i k₃ = 0)
    -- reserve gadget on k₄ (reserve value 1/2) for the NAND gadget
    (hA₄B₄ : A₄ ≠ B₄) (hcA₄ : c ≠ A₄) (hcB₄ : c ≠ B₄)
    (g4a : j₄₁ ≠ j₄₂) (g4b : j₄₁ ≠ k₄) (g4c : j₄₂ ≠ k₄)
    (vA₄1 : I.val A₄ j₄₁ = 0) (vA₄2 : I.val A₄ j₄₂ = 1) (vA₄t : I.val A₄ k₄ = 1 / 2)
    (vB₄1 : I.val B₄ j₄₁ = 1 / 4) (vB₄2 : I.val B₄ j₄₂ = 1 / 2) (vB₄t : I.val B₄ k₄ = 1 / 4)
    (vA₄0 : ∀ j, j ≠ j₄₁ → j ≠ j₄₂ → j ≠ k₄ → I.val A₄ j = 0)
    (vB₄0 : ∀ j, j ≠ j₄₁ → j ≠ j₄₂ → j ≠ k₄ → I.val B₄ j = 0)
    (w41 : ∀ i, i ≠ A₄ → i ≠ B₄ → I.val i j₄₁ = 0) (w42 : ∀ i, i ≠ A₄ → i ≠ B₄ → I.val i j₄₂ = 0)
    (u4 : ∀ i, i ≠ A₄ → i ≠ B₄ → i ≠ c → I.val i k₄ = 0)
    -- reserve gadget on i₂ (reserve value 1 + 2δ) for the NOT gadget
    (hA₆B₆ : A₆ ≠ B₆) (hoA₆ : o ≠ A₆) (hoB₆ : o ≠ B₆)
    (g6a : j₆₁ ≠ j₆₂) (g6b : j₆₁ ≠ i₂) (g6c : j₆₂ ≠ i₂)
    (vA₆1 : I.val A₆ j₆₁ = 0) (vA₆2 : I.val A₆ j₆₂ = 2 * (1 + 2 * δ)) (vA₆t : I.val A₆ i₂ = 1 + 2 * δ)
    (vB₆1 : I.val B₆ j₆₁ = (1 + 2 * δ) / 2) (vB₆2 : I.val B₆ j₆₂ = 1 + 2 * δ) (vB₆t : I.val B₆ i₂ = (1 + 2 * δ) / 2)
    (vA₆0 : ∀ j, j ≠ j₆₁ → j ≠ j₆₂ → j ≠ i₂ → I.val A₆ j = 0)
    (vB₆0 : ∀ j, j ≠ j₆₁ → j ≠ j₆₂ → j ≠ i₂ → I.val B₆ j = 0)
    (w61 : ∀ i, i ≠ A₆ → i ≠ B₆ → I.val i j₆₁ = 0) (w62 : ∀ i, i ≠ A₆ → i ≠ B₆ → I.val i j₆₂ = 0)
    (u6 : ∀ i, i ≠ A₆ → i ≠ B₆ → i ≠ o → I.val i i₂ = 0)
    -- reserve gadget on i₃ (reserve value 1) for the NOT gadget
    (hA₇B₇ : A₇ ≠ B₇) (hoA₇ : o ≠ A₇) (hoB₇ : o ≠ B₇)
    (g7a : j₇₁ ≠ j₇₂) (g7b : j₇₁ ≠ i₃) (g7c : j₇₂ ≠ i₃)
    (vA₇1 : I.val A₇ j₇₁ = 0) (vA₇2 : I.val A₇ j₇₂ = 2) (vA₇t : I.val A₇ i₃ = 1)
    (vB₇1 : I.val B₇ j₇₁ = 1 / 2) (vB₇2 : I.val B₇ j₇₂ = 1) (vB₇t : I.val B₇ i₃ = 1 / 2)
    (vA₇0 : ∀ j, j ≠ j₇₁ → j ≠ j₇₂ → j ≠ i₃ → I.val A₇ j = 0)
    (vB₇0 : ∀ j, j ≠ j₇₁ → j ≠ j₇₂ → j ≠ i₃ → I.val B₇ j = 0)
    (w71 : ∀ i, i ≠ A₇ → i ≠ B₇ → I.val i j₇₁ = 0) (w72 : ∀ i, i ≠ A₇ → i ≠ B₇ → I.val i j₇₂ = 0)
    (u7 : ∀ i, i ≠ A₇ → i ≠ B₇ → i ≠ o → I.val i i₃ = 0)
    -- parameters
    (hε : 0 < ε) (hδ : 0 < δ) (hβ0 : 0 ≤ β) (hβ : β < 1 / 6) (hM2 : 2 < (1 - β) * I.M)
    (hβε : β * (3 + 3 * ε) < ε) (hβδ : β * (3 + 2 * δ) < δ)
    (hMε : 1 + 3 * ε < (1 - β) ^ 4 * I.M) (hMδ : 1 + 2 * δ < (1 - β) ^ 4 * I.M)
    (hεδ : 1 + 3 * ε ≤ (1 - β) ^ 3 * (1 + δ))
    (hA : (1 + β) * ((1 + ε) / (2 * I.M) + 1 / 2) < 1 + 2 * ε)
    (hB : (1 + β) * ((1 + ε) / (2 * I.M) + 1 / 2 + (1 + 3 * ε) / (1 - β) ^ 2) < 2 + 2 * ε)
    (hA' : (1 + β) * ((1 + δ) / I.M) < 1 + δ)
    (hB' : (1 + β) * ((1 + δ) / I.M + (1 + 2 * δ) / (1 - β) ^ 2) < 2 + δ)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x)
    (vo0 : ∀ j, j ≠ i₁ → j ≠ i₂ → j ≠ i₃ → x o j = 0 ∨ I.val o j = 0) :
    ((1 - β) * I.M ≤ m a → (1 - β) * I.M ≤ m b → (1 - β) * I.M ≤ m o) ∧
      (m a ≤ 1 + ε → (1 - β) ^ 3 * m o ≤ 1 + 2 * δ) ∧
      (m b ≤ 1 + ε → (1 - β) ^ 3 * m o ≤ 1 + 2 * δ) := by
  sorry

end AutobidInapprox
