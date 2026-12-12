-- Prove2me | Theorems.hex_5c.hex_f0.Thm_SymBoolFunc_shiftSeries_inverse
-- name    : SymBoolFunc.shiftSeries_inverse
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:51.688169+00:00
-- url     : https://prove2.me/theorems/5cf038f8-b3c9-5140-bb4b-489989dc7f9e
-- title:
--   Inverting a polynomial shift operator by its reciprocal power series
-- statement:
--   Let $\varkappa:\mathbb N\to\mathbb C$ and $y:\mathbb Z\to\mathbb C$ be such that for every $k\in\mathbb Z$ the series $\sum_{j\ge0}\varkappa_j\,y_{k+j}$ is summable (for complex series this means absolutely convergent), and define $w_k=\sum_{j\ge0}\varkappa_j\,y_{k+j}$. Let $\Theta\in\mathbb C[z]$ be such that $\sum_j\varkappa_jz^j$ is the formal inverse of $\Theta$, i.e.
--   $$\sum_{i=0}^{m}[z^i]\Theta\;\varkappa_{m-i}=\mathbf 1_{m=0}\qquad(m\ge0).$$
--   Then
--   $$\Theta(\mathsf S)\,w=y,$$
--   where $(\mathsf Sw)_k=w_{k+1}$ and $\Theta(\mathsf S)w=\sum_i[z^i]\Theta\,\mathsf S^iw$.
--
--   In the proof of Proposition 6.6 (Separation) this justifies recovering a sequence from its image under $\Theta(\mathsf S)$ through the coefficients $\varkappa_j$ of $\Theta^{-1}$ (the identity $v_k=\sum_j\varkappa_j\tilde v_{k+j}$).
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 6.4, proof of Proposition 6.6 (Separation); auxiliary lemma of the Lean formalization. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/Separation.lean#L63-L113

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
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation

namespace SymBoolFunc

open Polynomial Finset
open scoped ComplexConjugate

theorem shiftSeries_inverse {κ : ℕ → ℂ} {y : ℤ → ℂ}
    (hs : ∀ k : ℤ, Summable fun j : ℕ ↦ κ j * y (k + j)) (Θ : ℂ[X])
    (hconv : ∀ m, ∑ i ∈ range (m + 1), Θ.coeff i * κ (m - i) = (1 : ℂ[X]).coeff m) :
    aeval sequenceShift Θ (fun k ↦ ∑' j : ℕ, κ j * y (k + j)) = y := by sorry

end SymBoolFunc
