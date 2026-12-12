-- Prove2me | Theorems.hex_ae.hex_6a.Thm_SymBoolFunc_omega_decay
-- name    : SymBoolFunc.omega_decay
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:52.087323+00:00
-- url     : https://prove2.me/theorems/ae6acd02-6b87-5f01-a856-378cf7fafc8f
-- title:
--   Leftward decay of a model-space recurrence bounded on a block
-- statement:
--   Let $\tfrac14\le q<1$, let $K\ge0$ and $a_1,\dots,a_K\in\mathbb C$ with $|a_j|\le q$, and put $\mathcal D_1(z)=\prod_{j=1}^K(1-\overline{a_j}z)$. Let $\omega:\mathbb Z\to\mathbb C$ satisfy $\mathcal D_1(\mathsf S)\omega=0$. Let $B\ge0$ be an integer and $M\ge0$ with $|\omega_k|\le M$ for $1\le k\le B$, and assume $16^Kq^B\le\tfrac12$. Then for every integer $k\le B$,
--   $$|\omega_k|\;\le\;M\sqrt{2B}\;4^K\,q^{(B-k)/2}.$$
--
--   This is the final step of the proof of Proposition 6.6 (Separation): applied with $q=e^{-\sigma}$ and $M=2V$, it gives $|\omega_k|\le2V\sqrt{2B}\,4^Ke^{-\sigma(B-k)/2}$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 6.4, last paragraph of the proof of Proposition 6.6 (Separation). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/Separation.lean#L379-L463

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

theorem omega_decay {K : ℕ} {q : ℝ} (hq : 1 / 4 ≤ q) (hq1 : q < 1) (a : Fin K → ℂ)
    (haq : ∀ j, ‖a j‖ ≤ q) {ω : ℤ → ℂ} (hω : TwoSidedPolynomialRecurrence ω (modelDen a))
    {B : ℕ} {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ k : ℤ, 1 ≤ k → k ≤ B → ‖ω k‖ ≤ M)
    (h₃ : 16 ^ K * q ^ B ≤ 1 / 2) (k : ℤ) (hk : k ≤ B) :
    ‖ω k‖ ≤ M * Real.sqrt (2 * B) * 4 ^ K * Real.sqrt q ^ (B - k).toNat := by sorry

end SymBoolFunc
