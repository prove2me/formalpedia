-- Prove2me | Theorems.hex_9e.hex_c4.Thm_Loeffen2009_theorem7
-- name    : Loeffen2009.theorem7
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T23:09:37.924975+00:00
-- url     : https://prove2.me/theorems/9ec450a2-25ff-573d-a5e5-ced8da2b8876
-- title:
--   Theorem 7: optimality from eventual monotonicity
-- statement:
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths. Assume the filtration is right-continuous and complete at time zero. Fix $q>0$, and let $W=W^{(q)}$ be its scale function. Let $\beta>0$ be the fixed transaction cost. Assume $W\in C^1(0,\infty)$. If $X$ has unbounded variation, assume in addition that $W'$ is Lipschitz on every compact interval contained in $(0,\infty)$. On $\mathcal D_\beta=\{(a,b):0\le a,\ b>a+\beta\}$ define $g(a,b)=(W(b)-W(a))/(b-a-\beta)$, and let $C^*$ be the set of its global minimisers. A pair is optimal if its two-threshold strategy is admissible for each $x\ge0$ and its expected discounted net dividends equal the supremum over admissible pure-jump strategies. Dividends are counted at or before ruin, and a positive lump sum incurs the cost $\beta$. If $(a,b)\in C^*$ and $W'$ is nondecreasing on $[b,\infty)$, then $(a,b)$ is optimal.
-- source:
--   R. L. Loeffen (2009), Insurance: Mathematics and Economics 45(1), 41–48, doi:10.1016/j.insmatheco.2009.03.002. Accepted manuscript (12 December 2008), https://pcwww.liv.ac.uk/~rlloeffe/preprints/impulse_revised-12-12-08.pdf, manuscript pp. 12.

import Definitions.hex_af.hex_da.Def_Loeffen2009_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2009.theorem7
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (β : ℝ) (hβ : 0 < β)
    (hsmooth : Loeffen2009.sufficientlySmooth X W)
    (p : ℝ × ℝ) (hp : p ∈ Loeffen2009.minimisers W β)
    (hmono : MonotoneOn (deriv W) (Ici p.2)) :
    Loeffen2009.optimal X q β p := by sorry
