-- Prove2me | Theorems.hex_7e.hex_3b.Thm_SFTvsICL_proposition_g_6
-- name    : SFTvsICL.proposition_g_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:03.012568+00:00
-- url     : https://prove2.me/theorems/7e3b359d-509c-5653-a526-879917b18edf
-- title:
--   Proposition G.6 — the root H*(x) of ex/√H − fx² = √(H − g) exists, is unique, and first increases then decreases
-- statement:
--   Let $e,f,g>0$ and $x_{\max}=e/(f\sqrt g)$. For every $0<x\le x_{\max}$, the equation $ex/\sqrt H-fx^2=\sqrt{H-g}$ (G.15) has exactly one solution $H^*(x)\ge g$. Moreover there is $x^*<x_{\max}$ such that $H^*$ is increasing on $(0,x^*]$ and decreasing on $(x^*,x_{\max}]$.
--
--   Differences from the source:
--   - reading: 'H*(x) is increasing on (0, x*] and decreasing on (x*, x_max]' → MonotoneOn / AntitoneOn (weak, p. 19) for the root function H*; reason: the paper's monotonicity convention is weak (p. 19); H*(x) is the unique root, so any function picking the roots is H*
-- source:
--   Fengzhuo Zhang, Zhuoran Yang and Dirk Bergemann, Supervised Fine-Tuning vs. In-Context Learning: An Equilibrium Analysis of LLM Personalization under Congestion, arXiv:2607.14371v1, Proposition G.6, p. 81

import Mathlib

namespace SFTvsICL

open Set

/-- **Proposition G.6** (arXiv:2607.14371v1, pp. 81–82). Let `e, f, g > 0` and consider
`ex/√H − fx² = √(H − g)` (G.15) for `H ≥ g` and `0 < x ≤ x_max = e/(f√g)`. For each such `x` the
solution `H*(x)` exists and is unique; and there is `x* < x_max` such that `H*` is increasing on
`(0, x*]` and decreasing on `(x*, x_max]` (weak monotonicity, p. 19). -/
theorem proposition_g_6 (e f g : ℝ) (he : 0 < e) (hf : 0 < f) (hg : 0 < g) :
    let xmax : ℝ := e / (f * Real.sqrt g)
    (∀ x ∈ Ioc 0 xmax, ∃! H : ℝ, g ≤ H ∧ e * x / Real.sqrt H - f * x ^ 2 = Real.sqrt (H - g)) ∧
    ∃ xs : ℝ, xs < xmax ∧ ∀ Hs : ℝ → ℝ,
      (∀ x ∈ Ioc 0 xmax, g ≤ Hs x ∧ e * x / Real.sqrt (Hs x) - f * x ^ 2 = Real.sqrt (Hs x - g)) →
        MonotoneOn Hs (Ioc 0 xs) ∧ AntitoneOn Hs (Ioc xs xmax) := by sorry

end SFTvsICL
