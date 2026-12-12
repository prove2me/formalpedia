-- Prove2me | Theorems.hex_cd.hex_56.Thm_SymBoolFunc_model_space_scale_bound
-- name    : SymBoolFunc.model_space_scale_bound
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:21.751178+00:00
-- url     : https://prove2.me/theorems/cd5630c3-ffc7-5a54-bb9d-0e2e83d2456e
-- title:
--   Dilation bound in the model space (behind Lemma 6.4)
-- statement:
--   Let $\tfrac14\le q<1$ and put $\varrho=q^{-1/2}$. Let $K\ge0$ be an integer, let $a_1,\dots,a_K\in\mathbb C$ with $|a_j|\le q$ for all $j$, put $\mathcal D_1(z)=\prod_{j=1}^K(1-\overline{a_j}z)$, and let $\rho\in\mathbb C[z]$ be a polynomial with $\deg\rho<K$. Then, for $f=\rho/\mathcal D_1$,
--   $$\int_{\mathbb T}\bigl|f(\varrho z)\bigr|^2\,dm(z)\;\le\;\frac{4}{15}\,\bigl(16^K-1\bigr)\int_{\mathbb T}|f(z)|^2\,dm(z),$$
--   where $\mathbb T$ is the unit circle and $m$ its normalized Haar (probability) measure.
--
--   This is the core estimate behind the first inequality of Lemma 6.4 (Model-space tail): since $\int_{\mathbb T}|f(\varrho z)|^2\,dm=\sum_j|[z^j]f|^2q^{-j}$ and $\frac4{15}(16^K-1)\le16^K$, it gives $\sum_j|[z^j]f|^2q^{-j}\le16^K\|f\|_2^2$.
--
--   **Formalization Note.** The $a_j$ need not be distinct or nonzero, and $K=0$ is allowed (then $\rho=0$ and both sides vanish). The integrals are taken with respect to the Haar probability measure on the unit circle (`circleNormSq`).
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 6.3, proof of Lemma 6.4 (Model-space tail); auxiliary lemma of the Lean formalization. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/ModelSpace.lean#L289-L504

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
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

namespace SymBoolFunc

open Polynomial Finset Metric MeasureTheory
open scoped ComplexConjugate

theorem model_space_scale_bound {q : ℝ} (hq : 1 / 4 ≤ q) (hq1 : q < 1) :
    ∀ (K : ℕ) (a : Fin K → ℂ), (∀ j, ‖a j‖ ≤ q) → ∀ ρ : ℂ[X], ρ.degree < K →
      circleNormSq (fun z ↦ ρ.eval ((Real.sqrt q)⁻¹ * z) /
          (modelDen a).eval ((Real.sqrt q)⁻¹ * z)) ≤
        4 / 15 * (16 ^ K - 1) * circleNormSq (fun z ↦ ρ.eval z / (modelDen a).eval z) := by sorry

end SymBoolFunc
