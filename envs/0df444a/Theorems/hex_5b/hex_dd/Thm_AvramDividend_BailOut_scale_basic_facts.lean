-- Prove2me | Theorems.hex_5b.hex_dd.Thm_AvramDividend_BailOut_scale_basic_facts
-- name    : AvramDividend.BailOut.scale_basic_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:55:38.004197+00:00
-- url     : https://prove2.me/theorems/5bddab2f-409b-5210-9244-a53e6bf948ee
-- title:
--   Basic properties of $W^{(q)}$: positivity, $W^{(q)\prime}>0$ continuous, $W/W^{\prime}$ nondecreasing
-- statement:
--   Basic regularity of the $q$-scale function used throughout the paper.
--
--   Let $X$ be a spectrally negative Lévy process satisfying the standing assumptions of the paper (no monotone paths, condition (3.3), and $\mathbb E|X_1|<\infty$), let $q>0$, and let $W = W^{(q)}$ be its $q$-scale function, characterized by $W(y)=0$ for $y<0$, continuity and monotonicity on $[0,\infty)$, and the Laplace transform (3.4). Then:
--
--   1. $W(x) > 0$ for every $x>0$;
--   2. $W$ is differentiable at every $x>0$ and $W'(x)>0$;
--   3. $x\mapsto W'(x)$ is continuous on $(0,\infty)$;
--   4. the ratio $x\mapsto W(x)/W'(x)$ is nondecreasing on $(0,\infty)$:
--   $$
--   0<a\le b \implies \frac{W(a)}{W'(a)} \le \frac{W(b)}{W'(b)}.
--   $$
--
--   These are the properties of $W^{(q)}$ recalled in Section 3.2 (continuous differentiability on $(0,\infty)$ under (3.3)) and noted after (3.14)–(3.15) (monotonicity of $W^{(q)}/W^{(q)\prime}$). They feed into Lemma 1, the analysis of $G$ and $d^*$, and the concavity of the candidate value function.
--
--   **Formalization Note** $W'$ is Lean's `deriv W`. The proof transfers the process to the Classical-mission structure via `AvramDividend.BailOut.classical_bridge` and uses the scale-function results proved there.
-- source:
--   Avram, Palmowski, Pistorius (2007), On the optimal dividend problem for a spectrally negative Lévy process, arXiv:math/0702893v1, Section 3.2 (p. 5, continuous differentiability of W^(q) under (3.3)) and Section 3.3 (p. 8, remark after (3.14): W^(q)/W^(q)′ increasing, eq. (3.15))

import Mathlib
import Definitions.hex_86.hex_40.Def_AvramDividend_BailOut_SpectrallyNegativeLevy
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction

open MeasureTheory
open scoped NNReal ENNReal

namespace AvramDividend.BailOut

theorem scale_basic_facts {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W) :
    (∀ x : ℝ, 0 < x → 0 < W x) ∧ (∀ x : ℝ, 0 < x → 0 < deriv W x) ∧
      (∀ x : ℝ, 0 < x → DifferentiableAt ℝ W x) ∧
      ContinuousOn (deriv W) (Set.Ioi 0) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → W a / deriv W a ≤ W b / deriv W b) := by sorry

end AvramDividend.BailOut
