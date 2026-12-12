-- Prove2me | Theorems.hex_7b.hex_58.Thm_SymBoolFunc_geomTailPoly_basic
-- name    : SymBoolFunc.geomTailPoly_basic
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:22.346748+00:00
-- url     : https://prove2.me/theorems/7b583148-5aeb-56a2-aace-5798d92fab79
-- title:
--   Degree and value at $0$ of the geometric-tail polynomial $\psi_{m,q}$
-- statement:
--   For $q\in\mathbb R$ and an integer $m\ge0$, $\psi_{m,q}$ is the geometric-tail polynomial of Section 9.2,
--   $$\psi_{m,q}(j)=\sum_{a=0}^{m}(-1)^a\binom ma q^{m-a}(1-q)^a\binom{j-1}a,\qquad \binom{j-1}a=\frac{(j-1)^{\underline a}}{a!},$$
--   regarded as a complex polynomial in $j$.
--
--   For every integer $m\ge0$ and $0<q<1$:
--   1. $\psi_{m,q}$ has degree exactly $m$ (as a polynomial in $j$);
--   2. $\psi_{m,q}(0)=1$.
--
--   These are the basic properties stated right after the definition of $\psi_{m',q}$ in Section 9.2. The normalization $\psi(0)=1$ makes the endpoint test $f(x)=\psi((x-u)/2)$ equal to one at the defect $t$, and the degree bound controls the degree of the test in Theorem 9.2 and in the long-agreement argument.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 9.2, properties stated after the definition of $\psi_{m',q}$. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/GeometricTails.lean#L219-L265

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
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails

namespace SymBoolFunc

open Polynomial Finset Metric
open scoped ComplexConjugate

theorem geomTailPoly_basic (m : ℕ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    (geomTailPoly m q).natDegree = m ∧ (geomTailPoly m q).eval 0 = 1 := by sorry

end SymBoolFunc
