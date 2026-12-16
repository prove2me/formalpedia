-- Prove2me | Theorems.hex_8d.hex_ee.Thm_Helfgott_etaStar_minor_arc_profile_book_gamma
-- name    : Helfgott.etaStar_minor_arc_profile_book_gamma
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T02:24:50.045762+00:00
-- url     : https://prove2.me/theorems/8deec47f-2a2d-52f5-9f0a-ef0bf8e342e6
-- title:
--   [gamma] Layered pointwise envelopes for the eta-star sum on the minor arcs (book normalisation)
-- statement:
--   True-gamma gamma-safe mirror of Helfgott.etaStar_minor_arc_profile_book. ## Pointwise envelopes for the eta-star exponential sum on the minor arcs
--
--   Let $x \ge 49\cdot 10^{25}$ and write $y = x/49$. For $n \ge 670$ let
--
--   $$\widehat g(y,n) \;=\; 1.398\,\max\bigl(g_x(y,n),\,h(y)\bigr) \;+\; \frac{17}{3}\Bigl(\frac{670}{n}\Bigr)^{3}$$
--
--   be the minor-arc envelope of Helfgott's notes (the function `ghatYbook`), where $g_x$ and $h$ are the fixed auxiliary envelopes of Chapter 12. Let $S_{\eta_*}(\alpha,x)$ denote the von Mangoldt weighted eta-star exponential sum (`coordinatedExpSum etaStar x α`), and let $\mathfrak M_{8,n}(y)$ be the parity-dependent major arcs (`majorArcs 8 n y`).
--
--   For a truncation level $r_2 > 150000$ satisfying $r_2 \le y^{1/3}/6$ and $2.16\cdot 10^{20}\, r_2 \le 670\,y$, the following four facts hold simultaneously:
--
--   1. **Monotonicity.** $\widehat g(y, n+1) \le \widehat g(y, n)$ for every $150000 \le n < r_2$.
--   2. **Nonnegativity.** $\widehat g(y, n) \ge 0$ for every $150000 \le n \le r_2$.
--   3. **Layered $\ell^\infty$ envelope.** For every $150000 \le n \le r_2$ and every $\alpha \notin \mathfrak M_{8,n}(y)$,
--      $$\bigl\|S_{\eta_*}(\alpha, x)\bigr\| \;\le\; y\,\widehat g(y, n).$$
--   4. **Base level.** For every $\alpha \notin \mathfrak M_{8,150000}(x)$ (the $x$-scale arcs at the base level),
--      $$\bigl\|S_{\eta_*}(\alpha, x)\bigr\| \;\le\; y\,\widehat g(y, 150000).$$
--
--   Facts 1–2 come from the antitone behaviour of $g_x$ on $[670,\, y^{1/3}/6]$ and the nonnegativity of the envelope (`ghatY_antitone`, `ghatY_nonneg`, `gx_antitoneOn`); fact 3 is the layered pointwise bound `norm_S_etaStar_le_ghat` off the level-$n$ major arcs at scale $y$; fact 4 combines the same bound at the base level with the base-gap bound `norm_S_etaStar_le_gap` for the annulus $\mathfrak M_{8,150000}(y) \setminus \mathfrak M_{8,150000}(x)$ together with `ghatY_r0_ge`. These are exactly the pointwise inputs consumed by the Abel-summation assembly of the minor-arc structure bound (14.49) in the book normalisation.
-- source:
--   True-gamma mirror of Helfgott.etaStar_minor_arc_profile_book; calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/MinorTotal.lean (hv₀/hvn, lines 396–411); underlying lemmas: MinorArcs/GMono.lean (gx_antitoneOn), MinorArcs/LinftyLevels.lean (ghatY_antitone, ghatY_nonneg, norm_S_etaStar_le_ghat), MinorArcs/BaseGap2.lean (norm_S_etaStar_le_gap), MinorArcs/MinorTotal.lean (ghatY_r0_ge). Book normalisation: κ = 49, y = x/49.

import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaStar_minor_arc_profile_book_gamma (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (r₂ : ℕ) (h150 : 150000 < r₂)
    (hrange : (r₂ : ℝ) ≤ (x / 49) ^ (1 / 3 : ℝ) / 6)
    (hxy : 2.16e20 * (r₂ : ℝ) ≤ 670 * (x / 49)) :
    (∀ n : ℕ, 150000 ≤ n → n < r₂ →
        ghatYbook (x / 49) ((n + 1 : ℕ) : ℝ) ≤ ghatYbook (x / 49) (n : ℝ)) ∧
    (∀ n : ℕ, 150000 ≤ n → n ≤ r₂ → 0 ≤ ghatYbook (x / 49) (n : ℝ)) ∧
    (∀ n : ℕ, 150000 ≤ n → n ≤ r₂ → ∀ α ∉ majorArcs 8 n (x / 49),
        ‖coordinatedExpSum etaStar x α‖ ≤ (x / 49) * ghatYbook (x / 49) (n : ℝ)) ∧
    (∀ α ∉ majorArcs 8 150000 x,
        ‖coordinatedExpSum etaStar x α‖ ≤ (x / 49) * ghatYbook (x / 49) ((150000 : ℕ) : ℝ)) := by
  sorry

end Helfgott
