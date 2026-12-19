-- Prove2me | Theorems.hex_5a.hex_22.Thm_AutobidInapprox_responsive_gap_needs_low_safe
-- name    : AutobidInapprox.responsive_gap_needs_low_safe
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:06:08.88782+00:00
-- url     : https://prove2.me/theorems/5a22fb14-c7c6-5d1a-a859-b0623eb351b3
-- title:
--   Responsive sequences with gap $2-\varepsilon$ need a safe multiplier below $\varepsilon M$
-- statement:
--   Let $I$ be an instance with at least one autobidder and nonnegative values, and let $(m^{(t)},x^{(t)})_{t=1}^T$ be an $(\alpha,\beta,\mu)$-approximate responsive learning sequence (Definition 4.7) with average welfare $\overline{\mathrm{Wel}}$. Let $\varepsilon>0$ and suppose
--
--   $$
--   (2-\varepsilon)\,\overline{\mathrm{Wel}}+(1-\varepsilon)\,|N|\,\beta\;<\;\sup_{x^*}\mathrm{Wel}(x^*).
--   $$
--
--   Then some autobidder $i$ has a small safe multiplier:
--
--   $$
--   m_{\mathrm{safe},i}\;<\;\varepsilon\,M .
--   $$
--
--   Theorem 4.9 shows that computing a responsive learning sequence that approximates the optimal one within $2-\varepsilon$ is NP-hard. This statement explains one feature of any such hard instance: some autobidder must have its safe multiplier, and hence the floor that Item 2 of Definition 4.7 places on its multipliers, below an $\varepsilon$ fraction of the cap. If every autobidder's safe multiplier is at least $\varepsilon M$, every responsive sequence is a $(2-\varepsilon)$-approximation up to the additive slack.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.7 Items 1-2 (p. 21), Theorem 4.9 (p. 22), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Responsive sequences with a welfare gap `2 − ε` need a small safe multiplier** (Definition 4.7,
Items 1-2, arXiv:2602.09110v1, p. 21, with the accounting of Proposition 2.6, p. 9, in view of
Theorem 4.9, p. 22). On an instance with at least one autobidder and nonnegative values, let the
sequence be an `(α, β, μ)`-approximate responsive learning sequence of length `T`, and let `ε > 0`.
If `(2 − ε) · SeqWel + (1 − ε) · |N| · β < sup_{x*} Wel(x*)`, then some autobidder has safe multiplier
`m_{safe,i} < ε · M`. -/
theorem responsive_gap_needs_low_safe {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (α β μ : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (h : I.IsResponsive T α β μ m x) (ε : ℝ) (hε : 0 < ε)
    (hgap : (2 - ε) * I.seqWelfare T x + (1 - ε) * (Fintype.card N : ℝ) * β <
      I.optAllocWelfare) :
    ∃ i, I.msafe μ i < ε * I.M := by
  sorry

end AutobidInapprox
