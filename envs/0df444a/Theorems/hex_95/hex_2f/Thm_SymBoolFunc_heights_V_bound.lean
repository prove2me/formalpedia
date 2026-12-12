-- Prove2me | Theorems.hex_95.hex_2f.Thm_SymBoolFunc_heights_V_bound
-- name    : SymBoolFunc.heights_V_bound
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:52.577625+00:00
-- url     : https://prove2.me/theorems/952fde2e-4da0-5971-9012-6668df1592f4
-- title:
--   The separation bound $V$ is at most $e^{C_1L}$
-- statement:
--   **Constants.** $c_1=e^{-3/2}/32$ and $C_d=4(10+224e^{3})$ are the constants of Theorem 4.1 (Central recurrence); $C_h$ (and $C_T$) are the positive constants of Proposition 5.8 (Standing bounds), fixed once and for all; $c_\eta=\min(1,c_1)/400$; $C_K=C_T/(c_\eta c_1)$; $C_1=(\log(4C_d)+10+C_h)\cdot\frac4{c_1}+C_K+\frac{2C_h}{c_1}$.
--
--   Let $M,\ell,L,h,\sigma,K$ be real numbers and $d_A,N$ integers such that
--   $$\ell>1,\quad 2\le M\le e^{\ell},\quad \frac{c_1\ell}4\le L,\quad 1\le d_A\le2C_dM^2\ell,\quad N+2\le e^{\ell},\quad h\le C_h\ell,\quad \sigma\le1,$$
--   $$\sigma N\le6K+32\ell+\sigma,\qquad \frac{64h}{\sigma}\le\frac{2C_h}{c_1}L,\qquad 0\le K\le C_KL .$$
--   Then the bound of Proposition 6.6 with $H=e^{\ell}$, $a=d_A$,
--   $$V=2e^{\ell}e^{h}\sqrt{d_A(N+2)}\,\exp\Bigl(\frac{\sigma(N+1)}8+\frac{64h}{\sigma}\Bigr),$$
--   satisfies
--   $$V\;\le\;e^{C_1L}.$$
--
--   In the proof of Proposition 6.7(b) this gives $\log V\le C\,M\ell/w$ (with $L=M\ell/w$) for the bound on the retained recurrence.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 6.5, proof of Proposition 6.7 (Heights), part (b); auxiliary lemma of the Lean formalization. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/Heights.lean#L628-L682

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

theorem heights_V_bound {M ℓ L h σ K : ℝ} {dA N : ℕ} (hℓ1 : 1 < ℓ) (hMℓ : M ≤ Real.exp ℓ)
    (hM : 2 ≤ M) (hLℓ : cOne * ℓ / 4 ≤ L) (hdA1 : 1 ≤ dA)
    (hdA : (dA : ℝ) ≤ 2 * CDeg * M ^ 2 * ℓ) (hN : (N : ℝ) + 2 ≤ Real.exp ℓ)
    (hhC : h ≤ standingConsts.Ch * ℓ) (hσ1 : σ ≤ 1)
    (hσN : σ * N ≤ 6 * K + 32 * ℓ + σ) (hσh : 64 * h / σ ≤ 2 * standingConsts.Ch / cOne * L)
    (hK0 : 0 ≤ K) (hK : K ≤ hgtCK * L) :
    separationV (Real.exp ℓ) h dA N σ ≤ Real.exp (hgtC1 * L) := by sorry

end SymBoolFunc
