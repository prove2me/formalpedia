-- Prove2me | Theorems.hex_bc.hex_3e.Thm_Loeffen2008_Full_lemma_five
-- name    : Loeffen2008.Full.lemma_five
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:58:45.770609+00:00
-- url     : https://prove2.me/theorems/bc3e789e-55b1-5759-a295-04e89bb6a98f
-- title:
--   Lemma 5: generator criterion at the last minimiser
-- statement:
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths on a filtered probability space satisfying the usual conditions. Let $q>0$ and write $W=W^{(q)}$ for its $q$-scale function. Suppose that $W\in C^1(0,\infty)$ and, if $X$ has unbounded variation, $W\in C^2(0,\infty)$. Define $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$. Set
--   $$S=\{a\geq0:d(a)\leq d(x)\text{ for every }x\geq0\},\qquad a^*=\sup S.$$
--   Then $S$ has greatest element $a^*$. If the jump integral defining $\Gamma v_{a^*}$ is integrable for every $x>a^*$ and
--   $$(\Gamma-q)v_{a^*}(x)\leq0,\qquad x>a^*,$$
--   then for every initial reserve $x\geq0$, the barrier strategy $\pi_{a^*}$ is admissible and its expected discounted dividend value satisfies
--   $$v_{\pi_{a^*}}(x)=v_{a^*}(x)=v_*(x),$$
--   where $v_{a^*}$ is the scale-function barrier value and $v_*$ is the supremum over all admissible strategies.
-- source:
--   R. L. Loeffen (2008), https://arxiv.org/pdf/0811.1862, reprint p. 6, Lemma 5.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Full.lemma_five
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : (ContDiffOn ℝ 1 W (Ioi 0) ∧
      (¬ X.BoundedVariation → ContDiffOn ℝ 2 W (Ioi 0)))) :
    let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
    let a := sSup S
    IsGreatest S a ∧
      ((∀ x : ℝ, a < x → X.GeneratorIntegrable (barrierValue W a) x ∧
        X.generator (barrierValue W a) x - q * barrierValue W a x ≤ 0) →
        (∀ x : ℝ, 0 ≤ x →
      IsAdmissible X x (barrierStrategy X x a) ∧
      dividendValue X q x (barrierStrategy X x a) = ENNReal.ofReal (barrierValue W a x) ∧
      valueFunction X q x = dividendValue X q x (barrierStrategy X x a))) := by sorry
