-- Prove2me | Theorems.hex_84.hex_be.Thm_Loeffen2008_Full_theorem_two
-- name    : Loeffen2008.Full.theorem_two
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:59:05.195599+00:00
-- url     : https://prove2.me/theorems/84be02f5-0586-5edf-a7f9-5c56bff58e6b
-- title:
--   Theorem 2: barrier optimality from eventual monotonicity
-- statement:
--   Let $X$ be a spectrally negative Lévy process with nonmonotone paths on a filtered probability space satisfying the usual conditions. Let $q>0$ and write $W=W^{(q)}$ for its $q$-scale function. Suppose that $W\in C^1(0,\infty)$ and, if $X$ has unbounded variation, $W\in C^2(0,\infty)$. Define $d(x)=W'(x)$ for $x>0$ and $d(0)=\liminf_{x\downarrow0}W'(x)$. Set
--   $$S=\{a\geq0:d(a)\leq d(x)\text{ for every }x\geq0\},\qquad a^*=\sup S.$$
--   Then $S$ has greatest element $a^*$. If $d$ is nondecreasing on $[a^*,\infty)$, the barrier at $a^*$ is optimal. For every initial reserve $x\geq0$, the barrier strategy $\pi_{a^*}$ is admissible and its expected discounted dividend value satisfies
--   $$v_{\pi_{a^*}}(x)=v_{a^*}(x)=v_*(x),$$
--   where $v_{a^*}$ is the scale-function barrier value and $v_*$ is the supremum over all admissible strategies.
-- source:
--   R. L. Loeffen (2008), https://arxiv.org/pdf/0811.1862, reprint p. 5, Theorem 2.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Full.theorem_two
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    let S : Set ℝ := {a | 0 ≤ a ∧ ∀ x : ℝ, 0 ≤ x → scaleDeriv W a ≤ scaleDeriv W x}
    let a := sSup S
    ((ContDiffOn ℝ 1 W (Ioi 0) ∧
      (¬ X.BoundedVariation → ContDiffOn ℝ 2 W (Ioi 0)))) →
      IsGreatest S a ∧ (MonotoneOn (scaleDeriv W) (Ici a) → (∀ x : ℝ, 0 ≤ x →
      IsAdmissible X x (barrierStrategy X x a) ∧
      dividendValue X q x (barrierStrategy X x a) = ENNReal.ofReal (barrierValue W a x) ∧
      valueFunction X q x = dividendValue X q x (barrierStrategy X x a))) := by sorry
