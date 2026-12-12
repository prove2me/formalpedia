-- Prove2me | Theorems.hex_7c.hex_61.Thm_Loeffen2009_lemma5
-- name    : Loeffen2009.lemma5
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:08:46.33233+00:00
-- url     : https://prove2.me/theorems/7c6197dc-0b02-543f-97e0-c91a36701bef
-- title:
--   Lemma 5: impulse intervention inequality
-- statement:
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths. Fix $q>0$, and let $W=W^{(q)}$ be its scale function. Let $\beta>0$ be the fixed transaction cost. Assume $W\in C^1(0,\infty)$. On $\mathcal D_\beta=\{(a,b):0\le a,\ b>a+\beta\}$ define $g(a,b)=(W(b)-W(a))/(b-a-\beta)$, and let $C^*$ be the set of its global minimisers. For $(a,b)\in C^*$ write $v_{a,b}$ for the analytic two-threshold value, equal to $W(x)/g(a,b)$ on $0\le x\le b$, to $x-a-\beta+W(a)/g(a,b)$ above $b$, and to zero on negative reserves. If $(a,b)\in C^*$, then $$v_{a,b}(x)-v_{a,b}(y)\ge x-y-\beta,\qquad x\ge y\ge0.$$
-- source:
--   R. L. Loeffen (2009), Insurance: Mathematics and Economics 45(1), 41–48, doi:10.1016/j.insmatheco.2009.03.002. Accepted manuscript (12 December 2008), https://pcwww.liv.ac.uk/~rlloeffe/preprints/impulse_revised-12-12-08.pdf, manuscript pp. 9–10.

import Definitions.hex_af.hex_da.Def_Loeffen2009_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2009.lemma5
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (β : ℝ) (hβ : 0 < β)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0))
    (p : ℝ × ℝ) (hp : p ∈ Loeffen2009.minimisers W β) :
    ∀ x y : ℝ, 0 ≤ y → y ≤ x →
      x-y-β ≤ Loeffen2009.analyticValue W β p.1 p.2 x -
        Loeffen2009.analyticValue W β p.1 p.2 y := by sorry
