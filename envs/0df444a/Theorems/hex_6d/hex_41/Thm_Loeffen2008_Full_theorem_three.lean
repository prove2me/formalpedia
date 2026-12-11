-- Prove2me | Theorems.hex_6d.hex_41.Thm_Loeffen2008_Full_theorem_three
-- name    : Loeffen2008.Full.theorem_three
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:59:26.753807+00:00
-- url     : https://prove2.me/theorems/6d41a5f9-5672-593c-ab68-247e4cacdf4e
-- title:
--   Theorem 3: complete monotonicity and barrier optimality
-- statement:
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths on a filtered probability space satisfying the usual conditions. Let $q>0$ and write $W=W^{(q)}$ for its $q$-scale function. Suppose that the Lévy measure of the negative jump magnitudes has density $\mu\in C^\infty(0,\infty)$ satisfying
--   $$(-1)^n\mu^{(n)}(z)\geq0,\qquad z>0,\quad n=0,1,2,\ldots.$$
--    Define $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$. Set
--   $$S=\{a\geq0:d(a)\leq d(x)\text{ for every }x\geq0\},\qquad a^*=\sup S.$$
--   The set $S$ has greatest element $a^*$. The scale function belongs to $C^\infty(0,\infty)$, its derivative is strictly convex on $(0,\infty)$, and $d$ is nondecreasing on $[a^*,\infty)$. For every initial reserve $x\geq0$, the barrier strategy $\pi_{a^*}$ is admissible and its expected discounted dividend value satisfies
--   $$v_{\pi_{a^*}}(x)=v_{a^*}(x)=v_*(x),$$
--   where $v_{a^*}$ is the scale-function barrier value and $v_*$ is the supremum over all admissible strategies.
-- source:
--   R. L. Loeffen (2008), https://arxiv.org/pdf/0811.1862, reprint p. 5, Theorem 3.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Full.theorem_three
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (μ : ℝ → ℝ) (hμ : ContDiffOn ℝ ⊤ μ (Ioi 0))
    (hcm : ∀ (n : ℕ) (x : ℝ), 0 < x →
      0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n μ (Ioi 0) x)
    (hdensity : X.ν = volume.withDensity
      (fun z : ℝ => if z < 0 then ENNReal.ofReal (μ (-z)) else 0)) :
    let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
    let a := sSup S
    IsGreatest S a ∧ ContDiffOn ℝ ⊤ W (Ioi 0) ∧
      StrictConvexOn ℝ (Ioi 0) (deriv W) ∧
      MonotoneOn (scaleDeriv W) (Ici a) ∧
      (∀ x : ℝ, 0 ≤ x →
      IsAdmissible X x (barrierStrategy X x a) ∧
      dividendValue X q x (barrierStrategy X x a) = ENNReal.ofReal (barrierValue W a x) ∧
      valueFunction X q x = dividendValue X q x (barrierStrategy X x a)) := by sorry
