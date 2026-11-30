-- Prove2me | Theorems.hex_98.hex_85.Thm_AvramDividend_BailOut_T1_step_two_sided
-- name    : AvramDividend.BailOut.T1.step_two_sided
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:05:42.845313+00:00
-- url     : https://prove2.me/theorems/98853886-e375-5104-af79-11f2eb845a97
-- title:
--   Two-sided one-step bound for affine-plus-exponential test functions
-- statement:
--   Two-sided one-step bound for affine-plus-exponential test functions.
--
--   Let $X$ satisfy the standing assumptions, $q>0$, $C,\varepsilon,r>0$, and let $g(y)=\alpha y+\beta+\sum_{k=0}^N c_ke^{ky}$ with
--
--   $$
--   \Bigl|\sum_kc_k(\psi(k)-q)e^{ky}+\alpha\,\mathbb E X_1-q(\alpha y+\beta)\Bigr|\le\varepsilon\qquad(-r\le y\le C+r),
--   $$
--
--   i.e. $|(\Gamma-q)g|\le\varepsilon$ there. Let $G$ be $g$ extended affinely with slope $s_1$ beyond $C+1$. Then both $(g,G)$ and $(-g,-G)$ have the one-step property: for $0\le s<t$ with $t-s$ small enough and all $\mathcal F_s$-measurable $V\in\{0,1\}$, $Z\in[0,C]$,
--
--   $$
--   e^{-q(t-s)}\mathbb E[V\,G(Z+X_t-X_s)]-\mathbb E[V\,g(Z)]\le 2\varepsilon(t-s),
--   $$
--
--   and the same with $(g,G)$ replaced by $(-g,-G)$.
-- source:
--   Avram, Palmowski, Pistorius (2007), Ann. Appl. Probab. 17(1), https://arxiv.org/abs/math/0702893, Theorem 1 (proof), Section 4

import Mathlib
import Definitions.hex_86.hex_40.Def_AvramDividend_BailOut_SpectrallyNegativeLevy
import Definitions.hex_5b.hex_2b.Def_AvramDividend_BailOut_ScaleFunction
import Definitions.hex_d5.hex_85.Def_AvramDividend_BailOut_BarrierCandidates
import Definitions.hex_a2.hex_13.Def_AvramDividend_BailOut_BailOutProblem
import Definitions.hex_4f.hex_55.Def_BailOutVFIface

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.T1

open AvramDividend.BailOut AvramDividend.BailOut.VF

theorem step_two_sided {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {C ε r : ℝ} (hC : 0 < C) (hε : 0 < ε) (hr : 0 < r)
    (α β : ℝ) {N : ℕ} (c : Fin (N + 1) → ℝ)
    (hgen : ∀ y : ℝ, -r ≤ y → y ≤ C + r →
      |expSumL Lv.triplet q c y + α * Lv.psiDerivZero - q * (α * y + β)| ≤ ε)
    (s₁ : ℝ) :
    StepProp Lv q C ε (affExp α β c) (linExt (affExp α β c) (C + 1) s₁) ∧
      StepProp Lv q C ε (fun y => -affExp α β c y)
        (fun y => -linExt (affExp α β c) (C + 1) s₁ y) := by sorry

end AvramDividend.BailOut.T1
