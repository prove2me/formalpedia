-- Prove2me | Theorems.hex_9c.hex_f7.Thm_AutobidInapprox_reserve_sim_price_approx
-- name    : AutobidInapprox.reserve_sim_price_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:28:01.971544+00:00
-- url     : https://prove2.me/theorems/9cf7045a-4fac-53fa-b58d-22f01b368636
-- title:
--   The embedded Li–Tang gadget acts as a reserve price under $\beta$-approximate equilibria: $p_t\in[r, r/(1-\beta)^2]$
-- statement:
--   Lemma B.1 ends with: "This is equivalent to having a reserve price of $r$ attached to the target item." This theorem is that statement for **approximate** autobidding equilibria (Definition 2.5), for a Li–Tang gadget embedded in an arbitrary instance.
--
--   Let $I$ be an instance with multiplier cap $M$ and $r>0$. Let $A\neq B$ be auxiliary autobidders, $j_1\neq j_2$ auxiliary items and $t$ a target item, arranged as in Table 6:
--
--   1. $A$ values $(j_1,j_2,t)$ at $(0,2r,r)$, $B$ values them at $(r/2,r,r/2)$, and both value every other item at $0$;
--   2. every other autobidder values $j_1$ and $j_2$ at $0$.
--
--   Suppose moreover that the target item is valued only by $A$, $B$ and one further autobidder $o$ (the "target autobidder", e.g. the output autobidder of a NOT or NAND gadget). If $0\le\beta<1/6$ and $2<(1-\beta)M$, then in every $\beta$-approximate autobidding equilibrium the price $p_t$ faced by $o$ on the target item, i.e. the highest competing bid, satisfies
--
--   $$
--   r\le p_t\le\frac{r}{(1-\beta)^2}.
--   $$
--
--   So the gadget simulates a reserve price $r$ up to a factor $(1-\beta)^{-2}$. This is the price hypothesis used by the approximate NOT and NAND lemmas, e.g. [NOT with input $M$](p2m:theorem/d8da342a-d874-5f65-ae9f-0d45ea9dcb18). It follows from the [embedded approximate Lemma B.1](p2m:theorem/d5a3da71-576a-512e-8465-57e95e672579).
--
--   **Formalization Note** The price $p_t$ is `I.highestOther m o t`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Appendix B, Lemma B.1 (p. 37, last sentence: 'equivalent to having a reserve price of r attached to the target item'), Table 6, footnote 13; Definition 2.5 and Remark 2.7

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **The Li–Tang gadget acts as a reserve price, for approximate equilibria**
(arXiv:2602.09110v1, Lemma B.1, p. 37: "This is equivalent to having a reserve price of `r`
attached to the target item"; Table 6, footnote 13; Definition 2.5 and Remark 2.7). In the setting
of the embedded gadget (auxiliary autobidders `A`, `B`, auxiliary items `j₁`, `j₂`, target item
`t`), suppose the target item is valued only by `A`, `B` and one further autobidder `o`. If
`0 ≤ β < 1/6` and `2 < (1 − β) M`, then in every `β`-approximate autobidding equilibrium the price
faced by `o` on the target item (the highest competing bid) lies in `[r, r/(1 − β)²]`. -/
theorem reserve_sim_price_approx {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (r β : ℝ) (A B o : N) (j₁ j₂ t : S) (hAB : A ≠ B) (hoA : o ≠ A) (hoB : o ≠ B)
    (h12 : j₁ ≠ j₂) (h1t : j₁ ≠ t) (h2t : j₂ ≠ t)
    (vA1 : I.val A j₁ = 0) (vA2 : I.val A j₂ = 2 * r) (vAt : I.val A t = r)
    (vB1 : I.val B j₁ = r / 2) (vB2 : I.val B j₂ = r) (vBt : I.val B t = r / 2)
    (vA0 : ∀ j, j ≠ j₁ → j ≠ j₂ → j ≠ t → I.val A j = 0)
    (vB0 : ∀ j, j ≠ j₁ → j ≠ j₂ → j ≠ t → I.val B j = 0)
    (v1 : ∀ i, i ≠ A → i ≠ B → I.val i j₁ = 0) (v2 : ∀ i, i ≠ A → i ≠ B → I.val i j₂ = 0)
    (vt : ∀ i, i ≠ A → i ≠ B → i ≠ o → I.val i t = 0)
    (hr : 0 < r) (hβ0 : 0 ≤ β) (hβ : β < 1 / 6) (hM : 2 < (1 - β) * I.M)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x) :
    r ≤ I.highestOther m o t ∧ (1 - β) ^ 2 * I.highestOther m o t ≤ r := by
  sorry

end AutobidInapprox
