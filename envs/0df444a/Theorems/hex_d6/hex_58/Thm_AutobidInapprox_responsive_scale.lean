-- Prove2me | Theorems.hex_d6.hex_58.Thm_AutobidInapprox_responsive_scale
-- name    : AutobidInapprox.responsive_scale
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:19:30.451484+00:00
-- url     : https://prove2.me/theorems/d6584585-44e3-5d6f-9f5f-85078b437450
-- title:
--   Rescaling responsive learning sequences: $m_{\mathrm{safe}}$ and $r^{(t)}$ invariant, $\beta\mapsto\eta\beta$
-- statement:
--   This theorem extends the scale invariance of Claim 2.3 to the responsive learning sequences of Definition 4.7, as needed when the label assignment gadget is rescaled by $\eta$ (footnotes 11-12).
--
--   Let $I$ be an instance and let $I_\eta$ be the instance obtained by multiplying every value by $\eta > 0$ (same multiplier cap $M$, reserve prices and signals). Fix a sequence $(\boldsymbol m^{(t)}, \boldsymbol x^{(t)})_{t}$. Then:
--
--   1. the safe multipliers coincide, $m_{\mathrm{safe},i}(I_\eta) = m_{\mathrm{safe},i}(I)$ for every autobidder $i$, because pacing domination (Definition 4.6) compares bids that all scale by the same factor $\eta$;
--   2. the cumulative value-to-payment ratios coincide, $r^{(t)}_i(I_\eta) = r^{(t)}_i(I)$, because cumulative values and second-price payments are both multiplied by $\eta$;
--   3. the sequence is an $(\alpha, \eta\beta, \mu)$-approximate responsive learning sequence for $I_\eta$ if and only if it is an $(\alpha, \beta, \mu)$-approximate responsive learning sequence for $I$.
--
--   So multipliers, allocations, $\alpha$ and $\mu$ are unaffected by rescaling, and only the additive RoS slack $\beta$ must be rescaled to $\eta\beta$. This is the rescaling used in the proof of Theorem 4.9 when the label assignment gadget is scaled by $\eta$.
--
--   **Formalization Note** Rescaling is the platform operation `Instance.scale η`. The ratio is the extended-real quotient `Instance.ratio` (with $0/0 = 0$ and $v/0=\infty$ for $v>0$), and Definition 4.7 is `Instance.IsResponsive T α β μ m x`.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definition 4.7 (p. 21), Definition 4.6 (p. 20), footnotes 11-12 (pp. 20, 32), Claim 2.3 (p. 8)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Rescaling responsive learning sequences** (arXiv:2602.09110v1, Definition 4.7 with footnotes
11-12, pp. 20 and 32: the label assignment gadget is rescaled by `η`, "so `β` needs to be rescaled
as well"; cf. Claim 2.3). Multiplying every value by `η > 0` leaves the safe multipliers
`m_{safe,i}` and the value-to-payment ratios `r^{(t)}_i` unchanged, and a sequence is an
`(α, ηβ, μ)`-approximate responsive learning sequence for the rescaled instance iff it is an
`(α, β, μ)`-approximate responsive learning sequence for the original instance. -/
theorem responsive_scale {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (η : ℝ)
    (hη : 0 < η) (T : ℕ) (α β μ : ℝ) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) :
    (∀ i, (I.scale η).msafe μ i = I.msafe μ i) ∧
    (∀ i t, (I.scale η).ratio m x i t = I.ratio m x i t) ∧
    ((I.scale η).IsResponsive T α (η * β) μ m x ↔ I.IsResponsive T α β μ m x) := by
  sorry

end AutobidInapprox
