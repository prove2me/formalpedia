-- Prove2me | Theorems.hex_5f.hex_39.Thm_AvramDividend_BailOut_double_barrier_value_pos
-- name    : AvramDividend.BailOut.double_barrier_value_pos
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:32:19.521799+00:00
-- url     : https://prove2.me/theorems/5f39d420-974d-519a-974e-673b0106e146
-- title:
--   Value of $\bar\pi_{0,a}$ equals $\bar v_a$ ($a>0$)
-- statement:
--   Value of the double-barrier strategy $\bar\pi_{0,a}$, $a>0$ (Theorem 1 and formula (5.4)).
--
--   Let $X$ satisfy the standing assumptions, $q>0$, $\varphi>1$, $a>0$, $x\ge0$, and let $\bar\pi=(L,R)$ be a double-barrier policy on $[0,a]$ from initial capital $x$. Then $\bar\pi$ is admissible and its value is
--
--   $$
--   \mathbb E\Bigl[\int e^{-qt}dL_t\Bigr]-\varphi\,\mathbb E\Bigl[\int e^{-qt}dR_t\Bigr]=\bar v_a(x),
--   $$
--
--   where $\bar v_a(x)=\varphi\bigl(\bar Z(x)+\psi'(0+)/q\bigr)+Z(x)\frac{1-\varphi Z(a)}{qW(a)}$ for $x\le a$ and $\bar v_a(x)=x-a+\bar v_a(a)$ for $x>a$ (formula (5.4)). In particular both expectations are finite.
-- source:
--   Avram, Palmowski, Pistorius (2007), On the optimal dividend problem for a spectrally negative Lévy process, Ann. Appl. Probab. 17(1), https://arxiv.org/abs/math/0702893, Theorem 1, formula (5.4)

import Mathlib
import Definitions.hex_86.hex_40.Def_AvramDividend_BailOut_SpectrallyNegativeLevy
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Definitions.hex_d5.hex_85.Def_AvramDividend_BailOut_BarrierCandidates
import Definitions.hex_a2.hex_13.Def_AvramDividend_BailOut_BailOutProblem

open MeasureTheory
open scoped NNReal ENNReal

namespace AvramDividend.BailOut

theorem double_barrier_value_pos {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ)
    {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W)
    (a : ℝ) (ha : 0 < a) (x : ℝ) (hx : 0 ≤ x) (π : Policy Ω)
    (hπ : IsDoubleBarrier Lv a x π) :
    IsAdmissible Lv q x π ∧ policyValue P q φ π = ((vbar Lv q φ W a x : ℝ) : EReal) := by sorry

end AvramDividend.BailOut
