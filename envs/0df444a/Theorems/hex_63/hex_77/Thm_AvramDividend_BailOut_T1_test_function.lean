-- Prove2me | Theorems.hex_63.hex_77.Thm_AvramDividend_BailOut_T1_test_function
-- name    : AvramDividend.BailOut.T1.test_function
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:06:00.393131+00:00
-- url     : https://prove2.me/theorems/63779fb2-26c9-5825-9b62-b9d2dc88521b
-- title:
--   Exponential-sum test functions for the double-barrier Dynkin argument
-- statement:
--   Construction of smooth test functions for the Itô-free proof of Theorem 1.
--
--   Let $X$ satisfy the standing assumptions, $q>0$, $a>0$. Let $F:\mathbb R\to\mathbb R$ be continuous with $F(y)=F(0)+c_Ry$ for $y\le 0$, $C^2$ on $(0,\infty)$, with $F'(0+)=d_0$, and $q$-harmonic on $(0,\infty)$: the generator integrand of $F$ is $\nu$-integrable and $(\Gamma-q)F(y)=0$ for $y>0$. Then for every $\varepsilon>0$ there are $\beta$, $r>0$ and an exponential sum $c$ such that $g(y)=c_Ry+\beta+\sum_k c_ke^{ky}$ satisfies:
--
--   1. $|(\Gamma-q)g|\le\varepsilon$ on $[-r,a+r]$, where $(\Gamma-q)g(y)=\sum_kc_k(\psi(k)-q)e^{ky}+c_R\,\mathbb E X_1-q(c_Ry+\beta)$;
--   2. $|g-F|\le\varepsilon$ on $[0,a]$ and $|g'(a)-F'(a)|\le\varepsilon$;
--   3. for every $z>0$ the jump ratio $\rho_g(z)=(g(0)-g(-z))/z$ satisfies $|\rho_g(z)-c_R|\le\varepsilon+(|d_0-c_R|+\varepsilon)\min(1,\varepsilon/z)$, and $|g'(0)-c_R|\le|d_0-c_R|+2\varepsilon$.
--
--   These are the test functions used to telescope $e^{-qt}F(V_t)$ along the double-barrier strategy.
-- source:
--   Avram, Palmowski, Pistorius (2007), Ann. Appl. Probab. 17(1), https://arxiv.org/abs/math/0702893, Theorem 1 (proof), Section 4

import Mathlib
import Definitions.hex_86.hex_40.Def_AvramDividend_BailOut_SpectrallyNegativeLevy
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Definitions.hex_d5.hex_85.Def_AvramDividend_BailOut_BarrierCandidates
import Definitions.hex_a2.hex_13.Def_AvramDividend_BailOut_BailOutProblem
import Definitions.hex_5f.hex_5e.Def_BailOutT1Iface

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.T1

open AvramDividend.BailOut AvramDividend.BailOut.VF

theorem test_function {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {a : ℝ} (ha : 0 < a) (F : ℝ → ℝ) (cR d₀ : ℝ)
    (hlin : ∀ y : ℝ, y ≤ 0 → F y = F 0 + cR * y) (hcont : Continuous F)
    (hC2 : ContDiffOn ℝ 2 F (Ioi 0)) (hd₀ : Tendsto (deriv F) (𝓝[>] 0) (𝓝 d₀))
    (hgen : ∀ y : ℝ, 0 < y →
      Integrable (fun z => F (y + z) - F y - (if |z| < 1 then deriv F y * z else 0))
        Lv.triplet.ν ∧
      generator Lv.triplet F y - q * F y = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (β r : ℝ) (N : ℕ) (c : Fin (N + 1) → ℝ), 0 < r ∧
      (∀ y : ℝ, -r ≤ y → y ≤ a + r →
        |expSumL Lv.triplet q c y + cR * Lv.psiDerivZero - q * (cR * y + β)| ≤ ε) ∧
      (∀ y ∈ Icc 0 a, |affExp cR β c y - F y| ≤ ε) ∧
      |deriv (affExp cR β c) a - deriv F a| ≤ ε ∧
      (∀ z : ℝ, 0 < z →
        |jumpRatio (affExp cR β c) z - cR| ≤ ε + (|d₀ - cR| + ε) * min 1 (ε / z)) ∧
      |deriv (affExp cR β c) 0 - cR| ≤ |d₀ - cR| + 2 * ε := by sorry

end AvramDividend.BailOut.T1
