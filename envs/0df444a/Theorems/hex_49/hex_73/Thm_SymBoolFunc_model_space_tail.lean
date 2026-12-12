-- Prove2me | Theorems.hex_49.hex_73.Thm_SymBoolFunc_model_space_tail
-- name    : SymBoolFunc.model_space_tail
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:22.313765+00:00
-- url     : https://prove2.me/theorems/49739f59-5eaf-5e3e-9f27-49f3fcc33a45
-- title:
--   Lemma 6.4 (Model-space tail)
-- statement:
--   Let $\tfrac14\le q<1$, let $K\ge0$ be an integer and $a_1,\dots,a_K\in\mathbb C$ with $|a_j|\le q$. Put $\mathcal D_1(z)=\prod_{j=1}^K(1-\overline{a_j}z)$, let $\varrho_1\in\mathbb C[z]$ with $\deg\varrho_1<K$, and let $f=\varrho_1/\mathcal D_1$, viewed as a power series at $0$ with coefficients $[z^j]f$. Write $\|f\|_2^2=\sum_{j\ge0}|[z^j]f|^2$. Then:
--   1. the series $\sum_{j\ge0}|[z^j]f|^2q^{-j}$ and $\sum_{j\ge0}|[z^j]f|^2$ converge;
--   2. $$\sum_{j\ge0}|[z^j]f|^2\,q^{-j}\;\le\;16^K\,\|f\|_2^2;$$
--   3. for every integer $L\ge0$,
--   $$\sum_{j\ge L}|[z^j]f|^2\;\le\;16^K\,q^L\,\|f\|_2^2 .$$
--
--   These tail estimates for the finite-dimensional model space are used in the proof of Lemma 6.5 (Completion), to show that vectors orthogonal to the multiples of $\mathcal D_1$ have a small constant coefficient, and in the proof of Proposition 6.6 (Separation), to show that the outward modes $\omega$ decay away from the block.
--
--   **Formalization Note.** The manuscript assumes $K\ge1$ and distinct $a_j$; neither is needed here (the $a_j$ may also vanish).
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 6.3, Lemma 6.4 (lem:model-space-tail). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/ModelSpace.lean#L510-L586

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

theorem model_space_tail {K : ℕ} {q : ℝ} (hq : 1 / 4 ≤ q) (hq1 : q < 1)
    (a : Fin K → ℂ) (haq : ∀ j, ‖a j‖ ≤ q) (ρ₁ : ℂ[X]) (hρ : ρ₁.degree < K) :
    Summable (fun j ↦ ‖rationalCoeff ρ₁ (modelDen a) j‖ ^ 2 * q⁻¹ ^ j) ∧
      Summable (fun j ↦ ‖rationalCoeff ρ₁ (modelDen a) j‖ ^ 2) ∧
      ∑' j, ‖rationalCoeff ρ₁ (modelDen a) j‖ ^ 2 * q⁻¹ ^ j ≤
        16 ^ K * ∑' j, ‖rationalCoeff ρ₁ (modelDen a) j‖ ^ 2 ∧
      ∀ L : ℕ, ∑' j, ‖rationalCoeff ρ₁ (modelDen a) (j + L)‖ ^ 2 ≤
        16 ^ K * q ^ L * ∑' j, ‖rationalCoeff ρ₁ (modelDen a) j‖ ^ 2 := by sorry

end SymBoolFunc
