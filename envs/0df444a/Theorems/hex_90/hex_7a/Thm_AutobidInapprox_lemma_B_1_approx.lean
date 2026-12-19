-- Prove2me | Theorems.hex_90.hex_7a.Thm_AutobidInapprox_lemma_B_1_approx
-- name    : AutobidInapprox.lemma_B_1_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:56:24.479979+00:00
-- url     : https://prove2.me/theorems/907adf22-ab63-5afc-9f85-54dbfafba8e9
-- title:
--   Lemma B.1 (Li–Tang reserve gadget) for $\beta$-approximate equilibria: simulated reserve in $[r, r/(1-\beta)^2]$
-- statement:
--   This is the reserve price gadget of Li and Tang (Lemma B.1, Table 6) for **approximate** autobidding equilibria (Definition 2.5), as needed by Remark 2.7.
--
--   Let $r>0$ and $v\ge0$. The instance of Table 6 has three autobidders and three items, with valuations
--
--   | | Item 1 | Item 2 | Target item |
--   |---|---|---|---|
--   | Autobidder 1 | $0$ | $2r$ | $r$ |
--   | Autobidder 2 | $r/2$ | $r$ | $r/2$ |
--   | Target autobidder | $0$ | $0$ | $v$ |
--
--   multiplier cap $M$, and no reserve prices. Let $0\le\beta<1/6$ with $2<(1-\beta)M$, and let $(m,x)$ be any $\beta$-approximate autobidding equilibrium. Then the multipliers $m_1,m_2$ of Autobidders 1 and 2 satisfy
--
--   $$
--   (1-\beta)^2\,m_1\le1,\qquad (1-\beta)\,m_2\le2 .
--   $$
--
--   Consequently, the highest bid of Autobidders 1 and 2 on the target item satisfies
--
--   $$
--   r\;\le\;\max\Big(m_1r,\ m_2\frac r2\Big)\;\le\;\frac{r}{(1-\beta)^2}.
--   $$
--
--   For $\beta=0$ this recovers the upper half of Lemma B.1: $m_1=1$ (with $m_1\ge1$) and $m_2\le2$. The highest auxiliary bid on the target item is then exactly $r$, which is what lets the gadget simulate a reserve price $r$. Under Definition 2.5 the simulated reserve price lies in $[r,r/(1-\beta)^2]$. This is the approximate counterpart needed to carry the reserve-price gadgets of Lemmas 3.8 and 3.9 over to approximate equilibria.
--
--   **Formalization Note** Autobidders and items are indexed by `Fin 3` as in `reserveGadget`: index `0` is Autobidder 1, `1` is Autobidder 2, `2` is the target autobidder (and the target item). The paper's $m_1,m_2$ are `m 0`, `m 1`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Appendix B, Lemma B.1 and its proof (p. 37), Table 6 (reserve price gadget of Li and Tang 2024); Definition 2.5 and Remark 2.7

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Lemma B.1 (reserve price gadget of Li and Tang) for approximate equilibria**
(arXiv:2602.09110v1, Lemma B.1 and its proof, p. 37, Table 6; Definition 2.5 and Remark 2.7).
In any `β`-approximate autobidding equilibrium of the instance of Table 6 (reserve value `r > 0`,
target value `v ≥ 0`), with `0 ≤ β < 1/6` and `2 < (1 − β) M`, the multipliers of Autobidders 1
and 2 satisfy `(1 − β)² m₁ ≤ 1` and `(1 − β) m₂ ≤ 2`; hence the highest bid of Autobidders 1 and 2
on the target item lies in `[r, r/(1 − β)²]`, i.e. the gadget simulates a reserve price `≈ r`. -/
theorem lemma_B_1_approx (r v M β : ℝ) (hr : 0 < r) (hv : 0 ≤ v) (hβ0 : 0 ≤ β) (hβ : β < 1 / 6)
    (hM : 2 < (1 - β) * M) (m : Fin 3 → ℝ) (x : Fin 3 → Fin 3 → ℝ)
    (h : (reserveGadget r v M).IsApproxEquilibrium β m x) :
    (1 - β) ^ 2 * m 0 ≤ 1 ∧ (1 - β) * m 1 ≤ 2 ∧ r ≤ max (m 0 * r) (m 1 * (r / 2)) ∧
      (1 - β) ^ 2 * max (m 0 * r) (m 1 * (r / 2)) ≤ r := by
  sorry

end AutobidInapprox
