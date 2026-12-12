-- Prove2me | Theorems.hex_b6.hex_21.Thm_SymBoolFunc_norm_binTransform_endpointTest_le
-- name    : SymBoolFunc.norm_binTransform_endpointTest_le
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:22.859646+00:00
-- url     : https://prove2.me/theorems/b62198ca-5284-5d79-a963-e37be70cbfb9
-- title:
--   Local bound (9.4) for the transform of the endpoint test
-- statement:
--   For $q\in\mathbb R$ and an integer $m\ge0$, $\psi_{m,q}$ is the geometric-tail polynomial of Section 9.2,
--   $$\psi_{m,q}(j)=\sum_{a=0}^{m}(-1)^a\binom ma q^{m-a}(1-q)^a\binom{j-1}a,\qquad \binom{j-1}a=\frac{(j-1)^{\underline a}}{a!},$$
--   regarded as a complex polynomial in $j$.
--
--   Let $m\ge1$, $n$, $t$ be integers with $2t<n$, put $u=n-2t$, and let $0<q<1$. Assume
--   $$u\ge1,\qquad m(n+1)\le2u^2,\qquad 16u\le n .$$
--   Let $f(x)=\psi_{m,q}\bigl((x-u)/2\bigr)$ be the endpoint test and $H_\psi=\mathfrak B f$ its binomial transform (3.4),
--   $$(\mathfrak Bf)(x)=\sum_{k=0}^n\binom nk\Bigl(\frac{n-x}{2n}\Bigr)^k\Bigl(\frac{n+x}{2n}\Bigr)^{n-k}f(n-2k).$$
--   Then for every complex $x$ with $|x|\le16u$,
--   $$|H_\psi(x)|\;\le\;\Bigl(24\Bigl(1+\frac{(1-q)\cdot\frac{17}{2}u}{m}\Bigr)\Bigr)^{m}.$$
--
--   This is the bound $\log V_H\le m\log(24(1+8.5gu/m))$ of (9.4), used in the endpoint comparison (Theorem 9.2) to control the product $G_AH_\psi$ in (9.5).
--
--   **Formalization Note.** In the paper $q=q_t=t/(n-t)$ and $g=1-q_t$; here $q\in(0,1)$ is arbitrary and $g=1-q$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 9.2, local norm bound (9.4) for $H_\psi$. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/EndpointTest.lean#L344-L441

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest

namespace SymBoolFunc

open Polynomial Finset Metric

theorem norm_binTransform_endpointTest_le {m n t : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 0 < q)
    (hq1 : q < 1) (h2t : 2 * t < n) (hu1 : (1 : ℝ) ≤ ((n - 2 * t : ℕ) : ℝ))
    (hmn : (m : ℝ) * (n + 1) ≤ 2 * ((n - 2 * t : ℕ) : ℝ) ^ 2)
    (h16 : 16 * ((n - 2 * t : ℕ) : ℝ) ≤ n) {x : ℂ} (hx : ‖x‖ ≤ 16 * ((n - 2 * t : ℕ) : ℝ)) :
    ‖(binTransform n (endpointTest m q ((n - 2 * t : ℕ) : ℝ))).eval x‖ ≤
      (24 * (1 + (1 - q) * (17 / 2 * ((n - 2 * t : ℕ) : ℝ)) / m)) ^ m := by sorry

end SymBoolFunc
