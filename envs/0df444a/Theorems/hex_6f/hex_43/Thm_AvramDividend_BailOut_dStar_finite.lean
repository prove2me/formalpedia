-- Prove2me | Theorems.hex_6f.hex_43.Thm_AvramDividend_BailOut_dStar_finite
-- name    : AvramDividend.BailOut.dStar_finite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:32:13.617651+00:00
-- url     : https://prove2.me/theorems/6f437524-5813-598a-80e0-0b24777eeaa3
-- title:
--   Finiteness of the optimal barrier $d^*<\infty$
-- statement:
--   Finiteness of the optimal double-barrier level.
--
--   Let $X$ be a spectrally negative Lévy process satisfying the standing assumptions of the paper (no monotone paths, condition (3.3), and $\mathbb E|X_1|<\infty$), let $q>0$, $\varphi>1$, and let $W=W^{(q)}$ be the $q$-scale function of $X$, with $Z(x)=1+q\int_0^x W(z)\,dz$. Put
--
--   $$
--   G(a)=\bigl(\varphi Z(a)-1\bigr)W'(a)-\varphi q\,W(a)^2,\qquad d^*=\inf\{a>0:\ G(a)\le 0\}\in[0,\infty].
--   $$
--
--   Then $d^*<\infty$.
--
--   This is the first assertion of Proposition 3(ii) and of Theorem 3: the optimal double-barrier strategy $\bar\pi_{0,d^*}$ uses a finite upper barrier.
--
--   **Formalization Note** $d^*$ is the infimum in $[0,\infty]$ of $\mathrm{ofReal}(a)$ over $a>0$ with $G(a)\le0$, so the empty infimum is $\infty$.
-- source:
--   Avram, Palmowski, Pistorius (2007), On the optimal dividend problem for a spectrally negative Lévy process, Ann. Appl. Probab. 17(1), https://arxiv.org/abs/math/0702893, Proposition 3(ii), Theorem 3

import Mathlib
import Definitions.hex_86.hex_40.Def_AvramDividend_BailOut_SpectrallyNegativeLevy
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Definitions.hex_d5.hex_85.Def_AvramDividend_BailOut_BarrierCandidates
import Definitions.hex_a2.hex_13.Def_AvramDividend_BailOut_BailOutProblem

open MeasureTheory
open scoped NNReal ENNReal

namespace AvramDividend.BailOut

theorem dStar_finite {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ)
    {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W) :
    dStar q φ W < ⊤ := by sorry

end AvramDividend.BailOut
