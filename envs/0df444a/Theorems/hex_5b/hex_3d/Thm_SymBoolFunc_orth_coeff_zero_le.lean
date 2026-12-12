-- Prove2me | Theorems.hex_5b.hex_3d.Thm_SymBoolFunc_orth_coeff_zero_le
-- name    : SymBoolFunc.orth_coeff_zero_le
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:22.197353+00:00
-- url     : https://prove2.me/theorems/5b3dd6b5-d5db-5fd8-81e6-c1b99fe6f6c6
-- title:
--   Small constant coefficient on the orthogonal complement of the multiples of $\mathcal D_1$
-- statement:
--   Let $\tfrac14\le q<1$, let $K\ge0$ and $a_1,\dots,a_K\in\mathbb C$ with $0<|a_j|\le q$, and put $\mathcal D_1(z)=\prod_{j=1}^K(1-\overline{a_j}z)$. Let $N\ge K$ be an integer with $16^Kq^N\le\tfrac14$. Identify the space $\mathcal P_N$ of complex polynomials of degree at most $N$ with $\mathbb C^{N+1}$ through the coefficient vector $(g_0,\dots,g_N)$, equipped with the standard Hermitian inner product, and let $\mathsf V\subseteq\mathcal P_N$ be the subspace of polynomials divisible by $\mathcal D_1$. Then every $g\in\mathsf V^{\perp}$ satisfies
--   $$|g_0|^2\;\le\;\frac43\,16^K\,q^N\,\|g\|_2^2,\qquad \|g\|_2^2=\sum_{i=0}^N|g_i|^2 .$$
--
--   This is the estimate $|g(0)|^2\le\frac43\mathsf a_N\|g\|_2^2$ ($\mathsf a_N=16^Kq^N$) for $g\in\mathsf W=\mathsf V^\perp$ in the proof of Lemma 6.5 (Completion), from which the polynomial $\Theta=(1-g_*)/(1-t_*)$ close to $1$ is built.
--
--   **Formalization Note.** The $a_j$ need not be distinct.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 6.3, proof of Lemma 6.5 (Completion); auxiliary lemma of the Lean formalization. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/ModelSpace.lean#L619-L734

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

theorem orth_coeff_zero_le {K : ℕ} {q : ℝ} (hq : 1 / 4 ≤ q) (hq1 : q < 1)
    (a : Fin K → ℂ) (haq : ∀ j, ‖a j‖ ≤ q) (ha0 : ∀ j, a j ≠ 0) {N : ℕ} (hN : K ≤ N)
    (haN : 16 ^ K * q ^ N ≤ 1 / 4)
    (w : EuclideanSpace ℂ (Fin (N + 1)))
    (hw : w ∈ (polynomialMultipleSpace (N + 1) (modelDen a))ᗮ) :
    ‖w 0‖ ^ 2 ≤ 4 / 3 * (16 ^ K * q ^ N) * ‖w‖ ^ 2 := by sorry

end SymBoolFunc
