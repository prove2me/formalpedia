-- Prove2me | Theorems.hex_a4.hex_28.Thm_AutobidInapprox_lemma_B_1_approx_lower
-- name    : AutobidInapprox.lemma_B_1_approx_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:59:35.203134+00:00
-- url     : https://prove2.me/theorems/a4282539-7295-588d-9ce8-edae29279534
-- title:
--   Lemma B.1 lower half for $\beta$-approximate equilibria: $m_2\ge 2(1-\beta)$ in the Li–Tang reserve gadget
-- statement:
--   This is the first step of the proof of Lemma B.1 ("Autobidder 2 always selects a multiplier of at least 2, otherwise its RoS constraint is not binding") for **approximate** autobidding equilibria (Definition 2.5).
--
--   Let $r>0$. The instance of Table 6 (the reserve price gadget of Li and Tang) has three autobidders and three items, with valuations
--
--   | | Item 1 | Item 2 | Target item |
--   |---|---|---|---|
--   | Autobidder 1 | $0$ | $2r$ | $r$ |
--   | Autobidder 2 | $r/2$ | $r$ | $r/2$ |
--   | Target autobidder | $0$ | $0$ | $v$ |
--
--   multiplier cap $M\ge2$, and no reserve prices. Let $0\le\beta<1$ and let $(m,x)$ be any $\beta$-approximate autobidding equilibrium. Then the multiplier of Autobidder 2 satisfies
--
--   $$
--   m_2\ge2(1-\beta).
--   $$
--
--   Together with the [upper bounds for approximate equilibria](p2m:theorem/907adf22-ab63-5afc-9f85-54dbfafba8e9), this pins the auxiliary multipliers to $m_1\in[1,(1-\beta)^{-2}]$ and $m_2\in[2(1-\beta),2/(1-\beta)]$. These are the approximate versions of $m_1=1$ and $m_2=2$ in Lemma B.1.
--
--   **Formalization Note** Index `1` of `Fin 3` is Autobidder 2, so the paper's $m_2$ is `m 1`. The target value $v$ plays no role in this bound.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Appendix B, proof of Lemma B.1 (p. 37, first sentence), Table 6; Definition 2.5 and Remark 2.7

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Lemma B.1, lower half, for approximate equilibria** (arXiv:2602.09110v1, proof of Lemma B.1,
p. 37: "Autobidder 2 always selects a multiplier of at least 2, otherwise its RoS constraint is not
binding"; Table 6, Definition 2.5, Remark 2.7). In any `β`-approximate autobidding equilibrium of
the instance of Table 6 (reserve value `r > 0`) with `0 ≤ β < 1` and `2 ≤ M`, the multiplier of
Autobidder 2 is at least `2(1 − β)`. -/
theorem lemma_B_1_approx_lower (r v M β : ℝ) (hr : 0 < r) (hβ0 : 0 ≤ β) (hβ : β < 1)
    (hM : 2 ≤ M) (m : Fin 3 → ℝ) (x : Fin 3 → Fin 3 → ℝ)
    (h : (reserveGadget r v M).IsApproxEquilibrium β m x) :
    2 * (1 - β) ≤ m 1 := by
  sorry

end AutobidInapprox
