-- Prove2me | Theorems.hex_60.hex_75.Thm_Loeffen2009_one_dimensional_search
-- name    : Loeffen2009.one_dimensional_search
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T23:10:22.037867+00:00
-- url     : https://prove2.me/theorems/6075a334-a0c3-4dbd-a338-75ec3852ad42
-- title:
--   Section 4: one-dimensional threshold optimisation
-- statement:
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths. Fix $q>0$, and let $W=W^{(q)}$ be its scale function. Let $\beta>0$ be the fixed transaction cost. Suppose the Lévy measure has a nonnegative log-convex density $\pi$ of the negative jump magnitudes, allowing the identically zero density. Write $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$ in the extended reals. Let $a^*$ denote the real supremum of the global minimisers of $d$ on $[0,\infty)$. On $\mathcal D_\beta=\{(a,b):0\le a,\ b>a+\beta\}$ define $g(a,b)=(W(b)-W(a))/(b-a-\beta)$, and let $C^*$ be the set of its global minimisers. There exist $a'$, $B$ as in Theorem 8, a strictly decreasing matching function $s:(0,a')\to(a^*,\infty)$ with $W'(s(x))=W'(x)$, and $b_0>\max(\beta,a^*)$. The function $g_0(b)=g(0,b)$ is strictly decreasing on $(\beta,b_0)$ and strictly increasing on $(b_0,\infty)$, with $g_0(b_0)=W'(b_0)$. If $a'=0$ or $\beta\ge B$, then $C^*=\{(0,b_0)\}$. Otherwise $C^*=\{(c,s(c))\}$ for some $0<c<a'$ with $s(c)-c>\beta$, and $c$ is the unique solution of $g(x,s(x))=W'(x)$ among $0<x<a'$ with $s(x)-x>\beta$.
-- source:
--   R. L. Loeffen (2009), Insurance: Mathematics and Economics 45(1), 41–48, doi:10.1016/j.insmatheco.2009.03.002. Accepted manuscript (12 December 2008), https://pcwww.liv.ac.uk/~rlloeffe/preprints/impulse_revised-12-12-08.pdf, manuscript pp. 12–14. Derived combined proposition of the scalar minimisation procedure preceding Theorem 8.

import Definitions.hex_af.hex_da.Def_Loeffen2009_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2009.one_dimensional_search
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (β : ℝ) (hβ : 0 < β)
    (π : ℝ → ℝ) (hlc : Loeffen2009.logConvexDensity X π) :
    ∃ a : ℝ, ∃ B : EReal, ∃ s : ℝ → ℝ, ∃ b₀ : ℝ,
      Loeffen2009.derivativeShape W a ∧ Loeffen2009.criticalCost W a B ∧
      (∀ x ∈ Ioo 0 a, Loeffen2009.aStar W < s x ∧ deriv W (s x) = deriv W x) ∧
      StrictAntiOn s (Ioo 0 a) ∧
      max β (Loeffen2009.aStar W) < b₀ ∧
      StrictAntiOn (fun b => Loeffen2009.ratio W β (0,b)) (Ioo β b₀) ∧
      StrictMonoOn (fun b => Loeffen2009.ratio W β (0,b)) (Ioi b₀) ∧
      Loeffen2009.ratio W β (0,b₀) = deriv W b₀ ∧
      ((a = 0 ∨ B ≤ (β : EReal)) →
        Loeffen2009.minimisers W β = {(0,b₀)}) ∧
      ((0 < a ∧ (β : EReal) < B) →
        ∃ c : ℝ, c ∈ Ioo 0 a ∧ c+β < s c ∧
          Loeffen2009.minimisers W β = {(c,s c)} ∧
          Loeffen2009.ratio W β (c,s c) = deriv W c ∧
          (∀ x ∈ Ioo 0 a, x+β < s x →
            (Loeffen2009.ratio W β (x,s x) = deriv W x ↔ x = c))) := by sorry
