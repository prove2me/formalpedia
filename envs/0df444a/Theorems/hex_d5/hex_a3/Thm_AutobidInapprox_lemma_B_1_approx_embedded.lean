-- Prove2me | Theorems.hex_d5.hex_a3.Thm_AutobidInapprox_lemma_B_1_approx_embedded
-- name    : AutobidInapprox.lemma_B_1_approx_embedded
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:11:13.185502+00:00
-- url     : https://prove2.me/theorems/d5a3da71-576a-512e-8465-57e95e672579
-- title:
--   Embedded Li–Tang reserve gadget under $\beta$-approximate equilibria: simulated reserve in $[r, r/(1-\beta)^2]$
-- statement:
--   This is Lemma B.1 (the reserve price gadget of Li and Tang) for **approximate** autobidding equilibria (Definition 2.5), with the gadget **embedded in an arbitrary instance**. That is how footnote 13 incorporates the auxiliary autobidders into the reduction of Section 3.
--
--   Let $I$ be an autobidding instance with multiplier cap $M$, and let $r>0$. Suppose $I$ contains two auxiliary autobidders $A\neq B$, two auxiliary items $j_1\neq j_2$, and a target item $t\notin\{j_1,j_2\}$, such that:
--
--   1. $A$ values $(j_1,j_2,t)$ at $(0,\,2r,\,r)$ and $B$ values them at $(r/2,\,r,\,r/2)$, as in Table 6;
--   2. $A$ and $B$ value every other item at $0$;
--   3. every other autobidder values $j_1$ and $j_2$ at $0$ (but may value the target item $t$ arbitrarily).
--
--   Let $0\le\beta<1/6$ with $2<(1-\beta)M$. Then in every $\beta$-approximate autobidding equilibrium $(m,x)$ of $I$:
--
--   $$
--   (1-\beta)^2m_A\le1,\qquad 2(1-\beta)\le m_B\le\frac{2}{1-\beta},
--   $$
--
--   and the highest auxiliary bid on the target item satisfies
--
--   $$
--   r\le\max\Big(m_Ar,\;m_B\frac r2\Big)\le\frac{r}{(1-\beta)^2}.
--   $$
--
--   So, inside any instance, the gadget acts on the target item like a reserve price between $r$ and $r/(1-\beta)^2$. For $\beta=0$ this is Lemma B.1: $m_A=1$, $m_B=2$, simulated reserve exactly $r$. This is the form needed to carry the reserve-price gadgets of Lemmas 3.8 and 3.9 over to Definition 2.5. It generalizes the standalone versions for the [upper bounds](p2m:theorem/907adf22-ab63-5afc-9f85-54dbfafba8e9) and [lower bound](p2m:theorem/a4282539-7295-588d-9ce8-edae29279534).
--
--   **Formalization Note** The paper's Autobidder 1 and Autobidder 2 are `A` and `B`; Item 1 and Item 2 are `j₁` and `j₂`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Appendix B: Lemma B.1, its proof and footnote 13 (p. 37), Table 6 (Li and Tang 2024); Definition 2.5 and Remark 2.7

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Lemma B.1 for approximate equilibria, gadget embedded in a larger instance**
(arXiv:2602.09110v1, Appendix B: Lemma B.1, its proof and footnote 13, p. 37, Table 6;
Definition 2.5 and Remark 2.7). Let `I` be any instance containing a copy of the reserve price
gadget of Li and Tang with reserve value `r > 0`: auxiliary autobidders `A` (Autobidder 1) and `B`
(Autobidder 2) and auxiliary items `j₁` (Item 1), `j₂` (Item 2) such that `A` values `(j₁, j₂, t)`
at `(0, 2r, r)`, `B` values them at `(r/2, r, r/2)`, `A` and `B` value every other item at `0`, and
every other autobidder values `j₁` and `j₂` at `0`; the target item `t` may be valued arbitrarily
by the other autobidders. If `0 ≤ β < 1/6` and `2 < (1 − β) M`, then in every `β`-approximate
autobidding equilibrium `(1 − β)² m_A ≤ 1`, `2(1 − β) ≤ m_B`, `(1 − β) m_B ≤ 2`, and the highest
auxiliary bid on the target item lies in `[r, r/(1 − β)²]`. -/
theorem lemma_B_1_approx_embedded {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (r β : ℝ) (A B : N) (j₁ j₂ t : S) (hAB : A ≠ B) (h12 : j₁ ≠ j₂) (h1t : j₁ ≠ t) (h2t : j₂ ≠ t)
    (vA1 : I.val A j₁ = 0) (vA2 : I.val A j₂ = 2 * r) (vAt : I.val A t = r)
    (vB1 : I.val B j₁ = r / 2) (vB2 : I.val B j₂ = r) (vBt : I.val B t = r / 2)
    (vA0 : ∀ j, j ≠ j₁ → j ≠ j₂ → j ≠ t → I.val A j = 0)
    (vB0 : ∀ j, j ≠ j₁ → j ≠ j₂ → j ≠ t → I.val B j = 0)
    (v1 : ∀ i, i ≠ A → i ≠ B → I.val i j₁ = 0) (v2 : ∀ i, i ≠ A → i ≠ B → I.val i j₂ = 0)
    (hr : 0 < r) (hβ0 : 0 ≤ β) (hβ : β < 1 / 6) (hM : 2 < (1 - β) * I.M)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x) :
    (1 - β) ^ 2 * m A ≤ 1 ∧ 2 * (1 - β) ≤ m B ∧ (1 - β) * m B ≤ 2 ∧
      r ≤ max (m A * r) (m B * (r / 2)) ∧ (1 - β) ^ 2 * max (m A * r) (m B * (r / 2)) ≤ r := by
  sorry

end AutobidInapprox
