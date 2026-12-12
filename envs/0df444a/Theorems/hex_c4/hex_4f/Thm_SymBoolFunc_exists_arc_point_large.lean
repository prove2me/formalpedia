-- Prove2me | Theorems.hex_c4.hex_4f.Thm_SymBoolFunc_exists_arc_point_large
-- name    : SymBoolFunc.exists_arc_point_large
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:21.138779+00:00
-- url     : https://prove2.me/theorems/c44f2bdf-854e-51df-a30f-cf3daa98a087
-- title:
--   A point of an arc about $1$ where a polynomial is not too small (Jensen step)
-- statement:
--   Let $A\in\mathbb C[z]$ with $|A(0)|\ge1$, let $h>0$, and suppose $|A(z)|\le e^h$ for all $|z|=1$. Let $0<s\le\pi$. Then there is a real $\theta$ with $|\theta|\le s$ such that
--   $$\bigl|A(e^{i\theta})\bigr|\ge e^{-\pi h/s}.$$
--
--   By Jensen's formula the mean of $\log|A|$ over the unit circle is at least $\log|A(0)|\ge0$, so $\log|A|$ cannot be below $-\pi h/s$ on a whole arc of angular radius $s$. This is the first step of the proof of the angular count (Lemma 5.7), applied after rotating the arc to be centered at $1$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 5.4, proof of Lemma 5.7 (the Jensen step); auxiliary lemma of the Lean formalization. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/AngularCount.lean#L80-L149

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount

namespace SymBoolFunc

open Filter Polynomial Real MeasureTheory

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem exists_arc_point_large (A : ℂ[X]) (hA0 : 1 ≤ ‖A.eval 0‖) {h : ℝ} (hh : 0 < h)
    (hT : ∀ z : ℂ, ‖z‖ = 1 → ‖A.eval z‖ ≤ Real.exp h) {s : ℝ} (hs : 0 < s) (hsπ : s ≤ π) :
    ∃ θ : ℝ, |θ| ≤ s ∧ Real.exp (-(π * h / s)) ≤ ‖A.eval (circleMap 0 1 θ)‖ := by sorry

end SymBoolFunc
