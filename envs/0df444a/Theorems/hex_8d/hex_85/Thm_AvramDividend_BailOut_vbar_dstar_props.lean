-- Prove2me | Theorems.hex_8d.hex_85.Thm_AvramDividend_BailOut_vbar_dstar_props
-- name    : AvramDividend.BailOut.vbar_dstar_props
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:32:13.301421+00:00
-- url     : https://prove2.me/theorems/8d858e1a-a96b-57de-8f5f-fb03ee1437b1
-- title:
--   Regularity and generator inequality for $\bar v_{d^*}$
-- statement:
--   Regularity and generator properties of the candidate value function $\bar v_{d^*}$.
--
--   Let $X$ satisfy the standing assumptions, $q>0$, $\varphi>1$, $W=W^{(q)}$, $Z=1+qW\!*\!1$, $\bar Z(x)=\int_0^x Z$, and let $d^*$ be the optimal barrier level of (5.6) (interpreted as $0$ if $d^*=\infty$). Let $\bar v=\bar v_{d^*}$ be the function (5.4):
--
--   $$
--   \bar v(x)=\varphi\Bigl(\bar Z(x)+\frac{\psi'(0+)}{q}\Bigr)+Z(x)\,\frac{1-\varphi Z(d^*)}{qW(d^*)}\quad(x\le d^*),\qquad \bar v(x)=x-d^*+\bar v(d^*)\quad(x>d^*).
--   $$
--
--   Then:
--
--   1. $\bar v$ is continuous on $\mathbb R$ and $\bar v(x)=\bar v(0)+\varphi x$ for $x\le0$;
--   2. $\bar v$ is $C^2$ on $(0,\infty)$;
--   3. $1\le \bar v'(x)\le\varphi$ for every $x>0$;
--   4. for every $x>0$ the generator integrand of $\bar v$ is $\nu$-integrable and $(\Gamma-q)\bar v(x)\le0$.
--
--   These are exactly the hypotheses of the verification theorem, so together with it they give $\bar v_*\le\bar v_{d^*}$ (Theorem 3).
-- source:
--   Avram, Palmowski, Pistorius (2007), On the optimal dividend problem for a spectrally negative Lévy process, Ann. Appl. Probab. 17(1), https://arxiv.org/abs/math/0702893, Lemma 3(iv), Lemma 5, formula (5.4)

import Mathlib
import Definitions.hex_86.hex_40.Def_AvramDividend_BailOut_SpectrallyNegativeLevy
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Definitions.hex_d5.hex_85.Def_AvramDividend_BailOut_BarrierCandidates
import Definitions.hex_a2.hex_13.Def_AvramDividend_BailOut_BailOutProblem

open MeasureTheory
open scoped NNReal ENNReal

namespace AvramDividend.BailOut

theorem vbar_dstar_props {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ)
    {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W) :
    Continuous (vbar Lv q φ W (dStar q φ W).toReal) ∧
      (∀ x : ℝ, x ≤ 0 → vbar Lv q φ W (dStar q φ W).toReal x = vbar Lv q φ W (dStar q φ W).toReal 0 + φ * x) ∧
      ContDiffOn ℝ 2 (vbar Lv q φ W (dStar q φ W).toReal) (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → 1 ≤ deriv (vbar Lv q φ W (dStar q φ W).toReal) x ∧ deriv (vbar Lv q φ W (dStar q φ W).toReal) x ≤ φ) ∧
      (∀ x : ℝ, 0 < x →
        Integrable (fun y => vbar Lv q φ W (dStar q φ W).toReal (x + y) - vbar Lv q φ W (dStar q φ W).toReal x -
          (if |y| < 1 then deriv (vbar Lv q φ W (dStar q φ W).toReal) x * y else 0)) Lv.triplet.ν) ∧
      (∀ x : ℝ, 0 < x → generator Lv.triplet (vbar Lv q φ W (dStar q φ W).toReal) x - q * vbar Lv q φ W (dStar q φ W).toReal x ≤ 0) := by sorry

end AvramDividend.BailOut
