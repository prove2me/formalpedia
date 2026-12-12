-- Prove2me | Theorems.hex_d2.hex_89.Thm_SymBoolFunc_rationalCoeff_geomTail
-- name    : SymBoolFunc.rationalCoeff_geomTail
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:22.659863+00:00
-- url     : https://prove2.me/theorems/d289b4d8-abc9-522e-b8a0-3094d408e79c
-- title:
--   Generating function of the geometric-tail polynomial $\psi_{m,q}$
-- statement:
--   For $q\in\mathbb R$ and an integer $m\ge0$, $\psi_{m,q}$ is the geometric-tail polynomial of Section 9.2,
--   $$\psi_{m,q}(j)=\sum_{a=0}^{m}(-1)^a\binom ma q^{m-a}(1-q)^a\binom{j-1}a,\qquad \binom{j-1}a=\frac{(j-1)^{\underline a}}{a!},$$
--   regarded as a complex polynomial in $j$.
--
--   For every integer $m\ge0$, every real $q$ and every integer $i\ge0$, the $i$-th Taylor coefficient at $0$ of the rational function $(q-x)^m/(1-x)^{m+1}$ is $\psi_{m,q}(i+1)$; that is, as formal power series,
--   $$\frac{(q-x)^m}{(1-x)^{m+1}}\;=\;\sum_{i\ge0}\psi_{m,q}(i+1)\,x^i .$$
--
--   This generating-function identity is used to establish the squared-norm identity $\sum_{j\ge1}q^j\psi_{m,q}(j)^2=q^{m+1}/(1-q)$ and hence the tail bound of Lemma 9.1 (Geometric tails).
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 9.2, auxiliary to Lemma 9.1 (Geometric tails); auxiliary lemma of the Lean formalization. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/GeometricTails.lean#L73-L121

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

theorem rationalCoeff_geomTail (m : ℕ) (q : ℝ) (i : ℕ) :
    rationalCoeff ((C (q : ℂ) - X) ^ m) ((1 - X) ^ (m + 1)) i =
      (geomTailPoly m q).eval ((i + 1 : ℕ) : ℂ) := by sorry

end SymBoolFunc
