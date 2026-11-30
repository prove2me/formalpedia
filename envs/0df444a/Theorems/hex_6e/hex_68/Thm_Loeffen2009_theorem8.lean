-- Prove2me | Theorems.hex_6e.hex_68.Thm_Loeffen2009_theorem8
-- name    : Loeffen2009.theorem8
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T23:09:49.261826+00:00
-- url     : https://prove2.me/theorems/6e6836c6-d4fd-50d4-89b0-20b1f4fc269f
-- title:
--   Theorem 8: unique optimal threshold pair and critical cost
-- statement:
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths. Assume the filtration is right-continuous and complete at time zero. Fix $q>0$, and let $W=W^{(q)}$ be its scale function. Let $\beta>0$ be the fixed transaction cost. Suppose the Lévy measure has a nonnegative log-convex density $\pi$ of the negative jump magnitudes, allowing the identically zero density. Write $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Let $a^*$ denote the real supremum of the global minimisers of $d$ on $[0,\infty)$. On $\mathcal D_\beta=\{(a,b):0\le a,\ b>a+\beta\}$ define $g(a,b)=(W(b)-W(a))/(b-a-\beta)$, and let $C^*$ be the set of its global minimisers. A pair is optimal if its two-threshold strategy is admissible for each $x\ge0$ and its expected discounted net dividends equal the supremum over admissible pure-jump strategies. Dividends are counted at or before ruin, and a positive lump sum incurs the cost $\beta$. There exist a shape threshold $a'\in[0,a^*]$ as in Proposition 1, a critical cost $B\in[-\infty,\infty]$, and a unique minimising pair $(c_1^*,c_2^*)\in\mathcal D_\beta$. The pair is optimal, and every optimal two-threshold pair $0\le c_1<c_2$ equals it. Define $B=0$ if $a'=0$; if $a'>0$ and $d(0)=+\infty$, set $B=+\infty$; otherwise there is $z>a^*$ with $d(z)=d(0)$ and $B=z-(W(z)-W(0))/d(0)$. Then $$c_1^*=0\quad\Longleftrightarrow\quad \beta\ge B\ \text{or}\ a'=0.$$
-- source:
--   R. L. Loeffen (2009), Insurance: Mathematics and Economics 45(1), 41–48, doi:10.1016/j.insmatheco.2009.03.002. Accepted manuscript (12 December 2008), https://pcwww.liv.ac.uk/~rlloeffe/preprints/impulse_revised-12-12-08.pdf, manuscript pp. 12–14.

import Definitions.hex_af.hex_da.Def_Loeffen2009_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2009.theorem8
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (β : ℝ) (hβ : 0 < β)
    (π : ℝ → ℝ) (hlc : Loeffen2009.logConvexDensity X π) :
    ∃ a : ℝ, ∃ B : EReal, ∃ p : ℝ × ℝ,
      Loeffen2009.derivativeShape W a ∧ Loeffen2009.criticalCost W a B ∧
      Loeffen2009.minimisers W β = {p} ∧
      p ∈ Loeffen2009.domain β ∧ Loeffen2009.optimal X q β p ∧
      (∀ r : ℝ × ℝ, 0 ≤ r.1 → r.1 < r.2 →
        Loeffen2009.optimal X q β r → r = p) ∧
      (p.1 = 0 ↔ B ≤ (β : EReal) ∨ a = 0) := by sorry
