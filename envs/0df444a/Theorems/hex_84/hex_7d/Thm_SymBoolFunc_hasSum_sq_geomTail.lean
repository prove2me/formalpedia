-- Prove2me | Theorems.hex_84.hex_7d.Thm_SymBoolFunc_hasSum_sq_geomTail
-- name    : SymBoolFunc.hasSum_sq_geomTail
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:33.809867+00:00
-- url     : https://prove2.me/theorems/847d5da7-3b7a-5442-bb74-a94a509174f2
-- title:
--   Squared-norm identity for the geometric-tail polynomials
-- statement:
--   For $q\in\mathbb R$ and an integer $m\ge0$, $\psi_{m,q}$ is the geometric-tail polynomial of Section 9.2,
--   $$\psi_{m,q}(j)=\sum_{a=0}^{m}(-1)^a\binom ma q^{m-a}(1-q)^a\binom{j-1}a,\qquad \binom{j-1}a=\frac{(j-1)^{\underline a}}{a!},$$
--   regarded as a complex polynomial in $j$.
--
--   For every integer $m\ge0$ and $0<q<1$, the series below converges and
--   $$\sum_{i\ge0}q^{i}\,\bigl|\psi_{m,q}(i+1)\bigr|^2\;=\;\frac{q^{m}}{1-q},$$
--   equivalently $\sum_{j\ge1}q^j|\psi_{m,q}(j)|^2=q^{m+1}/(1-q)$.
--
--   This is the Meixner squared-norm formula displayed in the proof of Lemma 9.1 (Geometric tails); combined with Cauchy–Schwarz it yields the tail bound $\sum_{j\ge1}q^j|\psi_{m,q}(j)|\le q^{(m+2)/2}/(1-q)$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 9.2, proof of Lemma 9.1 (Geometric tails). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/GeometricTails.lean#L123-L190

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

theorem hasSum_sq_geomTail (m : ℕ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    HasSum (fun i : ℕ ↦ q ^ i * ‖(geomTailPoly m q).eval ((i + 1 : ℕ) : ℂ)‖ ^ 2)
      (q ^ m / (1 - q)) := by sorry

end SymBoolFunc
