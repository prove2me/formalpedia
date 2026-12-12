-- Prove2me | Theorems.hex_92.hex_d2.Thm_SymBoolFunc_defectAngle_bounds
-- name    : SymBoolFunc.defectAngle_bounds
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:02.759223+00:00
-- url     : https://prove2.me/theorems/92d2ebda-6837-5982-a5bf-30f7d488141e
-- title:
--   Lemma 3.6(d) (Two-sided bounds on the defect angle $\alpha_t$)
-- statement:
--   For integers $n\ge1$ and $0\le t<n/2$, the **defect angle** $\alpha_t\in(0,\pi)$ is defined by $(2\cos(\alpha_t/2))^n=\binom nt$, i.e.
--   $$\alpha_t=2\arccos\Bigl(\tfrac12\binom nt^{1/n}\Bigr).$$
--   Let $n\ge2$, $2t<n$, and put $u=n-2t$. If $u\le n/128$, then
--   $$1.99\,\frac un\;\le\;\alpha_t\;\le\;2.017\,\frac un+\sqrt{\frac{8\log(n+1)}n}.$$
--
--   The defect angle measures the size $\binom nt$ of the binomial weight at the first defect $t$ in angular terms: roots of $P$ of angle below $\alpha_t$ carry weights larger than this defect. The estimate shows $\alpha_t\approx 2u/n$, which gives equation (4.17), $1.99\kappa\le\alpha_t\le2.02\kappa$ with $\kappa=u/n$, used in Sections 8 and 9.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 3.5, Definition 3.5 and Lemma 3.6(d). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/Coordinates.lean#L515-L628

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates

namespace SymBoolFunc

open Complex
open scoped Real

set_option maxHeartbeats 1000000 in

theorem defectAngle_bounds {n t : ℕ} (hn : 2 ≤ n) (ht : 2 * t < n)
    (hu : ((n - 2 * t : ℕ) : ℝ) ≤ n / 128) :
    1.99 * ((n - 2 * t : ℕ) : ℝ) / n ≤ defectAngle n t ∧
      defectAngle n t ≤
        2.017 * ((n - 2 * t : ℕ) : ℝ) / n + Real.sqrt (8 * Real.log (n + 1) / n) := by sorry

end SymBoolFunc
