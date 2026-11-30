-- Prove2me | Theorems.hex_78.hex_0a.Thm_AvramDividend_BailOut_double_barrier_value_zero
-- name    : AvramDividend.BailOut.double_barrier_value_zero
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:32:13.587361+00:00
-- url     : https://prove2.me/theorems/780a4c05-740c-5be2-a281-46b023fb4bac
-- title:
--   Value of $\bar\pi_{0,0}$ equals $\bar v_0$
-- statement:
--   Value of the zero-barrier strategy $\bar\pi_{0,0}$ for a compound Poisson process with drift (formula (5.5)).
--
--   Let $X$ satisfy the standing assumptions with $\sigma=0$ and $\nu(-\infty,0)<\infty$, let $q>0$, $\varphi>1$, $x\ge0$, and let $\bar\pi=(L,R)$ be a double-barrier policy with $a=0$ from initial capital $x$ (so $V_t=0$ for all $t>0$ and $dL\perp dR$). Then $\bar\pi$ is admissible and its value equals
--
--   $$
--   \bar v_0(x)=x+\varphi\frac{\psi'(0+)}{q}+\frac{1-\varphi}{qW(0)},
--   $$
--
--   which is formula (5.4) at $a=0$ (equivalently (5.5), since $W(0)=1/d$).
-- source:
--   Avram, Palmowski, Pistorius (2007), On the optimal dividend problem for a spectrally negative Lévy process, Ann. Appl. Probab. 17(1), https://arxiv.org/abs/math/0702893, formula (5.4)-(5.5)

import Mathlib
import Definitions.hex_86.hex_40.Def_AvramDividend_BailOut_SpectrallyNegativeLevy
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Definitions.hex_d5.hex_85.Def_AvramDividend_BailOut_BarrierCandidates
import Definitions.hex_a2.hex_13.Def_AvramDividend_BailOut_BailOutProblem

open MeasureTheory
open scoped NNReal ENNReal

namespace AvramDividend.BailOut

theorem double_barrier_value_zero {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {φ : ℝ} (hφ : 1 < φ)
    {W : ℝ → ℝ} (hW : Lv.triplet.IsScaleFunction q W)
    (hσ : Lv.triplet.σ = 0) (hν : Lv.triplet.ν (Set.Iio 0) < ⊤)
    (x : ℝ) (hx : 0 ≤ x) (π : Policy Ω) (hπ : IsDoubleBarrier Lv 0 x π) :
    IsAdmissible Lv q x π ∧ policyValue P q φ π = ((vbar Lv q φ W 0 x : ℝ) : EReal) := by sorry

end AvramDividend.BailOut
