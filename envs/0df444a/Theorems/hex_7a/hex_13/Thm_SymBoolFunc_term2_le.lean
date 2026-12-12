-- Prove2me | Theorems.hex_7a.hex_13.Thm_SymBoolFunc_term2_le
-- name    : SymBoolFunc.term2_le
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:47:28.187684+00:00
-- url     : https://prove2.me/theorems/7a1391e6-32dc-5d2c-85f6-c8bea5e86c1f
-- title:
--   Numerical bound $\le e^{-4}$ for the comparison term (Step 2 of Theorem 9.2)
-- statement:
--   Let $m\ge1$ and $B_Q\le6m$ be nonnegative integers, and let $\ell,C_h,H_0,S,\mathcal L,H_A,V_H,n,u,\varsigma,\Sigma_{\rm low},\Sigma_{\rm high}$ be real numbers with
--   1. $0\le H_A\le e^{C_h\ell}$ and $0\le V_H\le e^{m(\mathcal L+7)}$;
--   2. $S=m\,e^{\mathcal L}$ and $\mathcal L\ge200$;
--   3. $(C_h+3)\ell+H_0+8\le m$, $\ell\ge0$, $n\ge0$, and $n+1\le e^\ell$;
--   4. $2\varsigma/u=e^{-\mathcal L/4}$, $\varsigma^2/(4n)=\frac m{16}e^{\mathcal L/2}$, and $50n(u/n)^2=50S$;
--   5. $0\le\Sigma_{\rm low}\le e^{H_0+\ell}$ and $0\le\Sigma_{\rm high}\le e^{H_0+\ell}$.
--
--   Then
--   $$(n+1)\Bigl(2H_A9^{B_Q}\Bigl(\frac{2\varsigma}u\Bigr)^{16m+1}V_H+2H_A60^{B_Q}34^{16m+1}V_H\bigl(e^{-\varsigma^2/(4n)}+e^{-50n(u/n)^2}\bigr)\Bigr)(\Sigma_{\rm low}+\Sigma_{\rm high})\le e^{-4}.$$
--
--   This is the arithmetic that turns the bound of Step 2 of Theorem 9.2 (with $N_T=16m$, the cutoff $\varsigma=\frac u2e^{-\mathcal L/4}$, and $\mathcal L=\log(S/m)$) into a term of size at most $e^{-4}$, after division by $\binom nt$; $\Sigma_{\rm low},\Sigma_{\rm high}$ stand for the weighted defect sums over $k\le t$ and $t<k\le\bar n$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 9.4, Step 2 of the proof of Theorem 9.2 (equation (9.12)); arithmetic lemma of the formalization. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/EndpointComparison.lean#L717-L784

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
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
import Definitions.hex_4f.hex_90.Def_SymBoolFunc_EndpointComparison

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

variable {W : WorkingBlock C} {η : ℝ}

theorem term2_le {m Z : ℕ} {ℓ Ch H₀ Sg L HA Vf n u ς Slow Shigh : ℝ} (hm1 : 1 ≤ m)
    (hZ : Z ≤ 6 * m) (hHA0 : 0 ≤ HA) (hHA : HA ≤ Real.exp (Ch * ℓ)) (hVf0 : 0 ≤ Vf)
    (hVf : Vf ≤ Real.exp (m * (L + 7))) (hSg : Sg = m * Real.exp L) (hL : 200 ≤ L)
    (hmH : (Ch + 3) * ℓ + H₀ + 8 ≤ m) (hℓ : 0 ≤ ℓ) (_hn0 : 0 ≤ n)
    (hn1 : n + 1 ≤ Real.exp ℓ) (hς : 2 * ς / u = Real.exp (-(L / 4)))
    (hς2 : ς ^ 2 / (4 * n) = m / 16 * Real.exp (L / 2)) (hS50 : 50 * n * (u / n) ^ 2 = 50 * Sg)
    (hSlow0 : 0 ≤ Slow) (hSlow : Slow ≤ Real.exp (H₀ + ℓ)) (hShigh0 : 0 ≤ Shigh)
    (hShigh : Shigh ≤ Real.exp (H₀ + ℓ)) :
    (n + 1) * (2 * HA * 9 ^ Z * (2 * ς / u) ^ (16 * m + 1) * Vf +
      2 * (HA * 60 ^ Z * 34 ^ (16 * m + 1) * Vf) *
        (Real.exp (-(ς ^ 2 / (4 * n))) + Real.exp (-(50 * n * (u / n) ^ 2)))) *
      (Slow + Shigh) ≤ Real.exp (-4) := by sorry

end SymBoolFunc
