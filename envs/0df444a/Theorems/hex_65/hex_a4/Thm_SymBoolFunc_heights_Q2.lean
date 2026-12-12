-- Prove2me | Theorems.hex_65.hex_a4.Thm_SymBoolFunc_heights_Q2
-- name    : SymBoolFunc.heights_Q2
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:52.669245+00:00
-- url     : https://prove2.me/theorems/65a49457-0692-5fb0-a96d-5f9f2b9901a3
-- title:
--   Height bound for the filtered defects outside the block (constant $C_3$)
-- statement:
--   **Constants.** $c_1=e^{-3/2}/32$ and $C_d=4(10+224e^{3})$ are the constants of Theorem 4.1 (Central recurrence); $C_h$ (and $C_T$) are the positive constants of Proposition 5.8 (Standing bounds), fixed once and for all; $c_\eta=\min(1,c_1)/400$; $C_K=C_T/(c_\eta c_1)$; $C_1=(\log(4C_d)+10+C_h)\cdot\frac4{c_1}+C_K+\frac{2C_h}{c_1}$; $C_3=C_1+(\log(16C_d/c_1+1)+5+C_h)\cdot\frac4{c_1}+\frac{64C_h}{c_1}$.
--
--   Let $M,\ell,L,V,h,\kappa,w$ be real numbers and $d_A\ge0$ an integer such that
--   $$\ell>1,\quad 2\le M\le e^{\ell},\quad L=\frac{M\ell}{w},\quad \frac{c_1\ell}4\le L,\quad w\ge1,\quad V\le e^{C_1L},$$
--   $$d_A\le2C_dM^2\ell,\qquad \frac{c_1w}{4M}\le\kappa\le1,\qquad h\le C_h\ell .$$
--   Then
--   $$e^{\ell}+V\sqrt{\frac{2d_A}{\kappa}}\;e^{h+16h/\kappa+\kappa/4}\;e^{\kappa/2}\;\le\;e^{(C_3+4/c_1)L}.$$
--
--   This is the numerical step behind the second envelope in Proposition 6.7(c): $|E|\le|X|+|v|$ with $|X|\le e^\ell$ and the prediction envelope of $v$ at rate $\kappa/2$ (one extra unit of distance giving the factor $e^{\kappa/2}$), so that the height is $O(M\ell/w)$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 6.5, proof of Proposition 6.7 (Heights), part (c); auxiliary lemma of the Lean formalization. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/Heights.lean#L723-L808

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
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

theorem heights_Q2 {M ℓ L V h κ w : ℝ} {dA : ℕ} (hℓ1 : 1 < ℓ) (hMℓ : M ≤ Real.exp ℓ)
    (hM : 2 ≤ M) (hLℓ : cOne * ℓ / 4 ≤ L) (hL : L = M * ℓ / w) (hw : 1 ≤ w)
    (hV : V ≤ Real.exp (hgtC1 * L)) (hdA : (dA : ℝ) ≤ 2 * CDeg * M ^ 2 * ℓ)
    (hκ : cOne * w / (4 * M) ≤ κ) (hκ1 : κ ≤ 1) (hhC : h ≤ standingConsts.Ch * ℓ) :
    Real.exp ℓ + V * Real.sqrt (2 * dA / κ) * Real.exp (h + 16 * h / κ + κ / 4) *
      Real.exp (κ / 2) ≤ Real.exp ((hgtC3 + 4 / cOne) * L) := by sorry

end SymBoolFunc
