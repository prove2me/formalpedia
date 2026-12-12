-- Prove2me | Theorems.hex_aa.hex_f4.Thm_SymBoolFunc_term4_le
-- name    : SymBoolFunc.term4_le
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:47:24.857986+00:00
-- url     : https://prove2.me/theorems/aaf4d502-c978-5c85-b631-325aa90ca3e1
-- title:
--   Numerical bound $\le e^{-4}$ for the opposite end (Step 4 of Theorem 9.2)
-- statement:
--   Let $m\ge1$ be an integer and let $\ell,C_h,H_0,S,\mathcal L,M_0,n,u,\Sigma_1,\Sigma_2$ be real numbers with
--   1. $0\le M_0\le\exp(C_h\ell+m\mathcal L+105m)$;
--   2. $S=m\,e^{\mathcal L}$ and $\mathcal L\ge200$;
--   3. $(C_h+3)\ell+H_0+8\le m$, $\ell\ge0$, $n\ge0$, and $n+1\le e^\ell$;
--   4. $u^2/(4n)=S/4$ and $50n(u/n)^2=50S$;
--   5. $0\le\Sigma_1\le e^{H_0+\ell}$ and $0\le\Sigma_2\le e^{H_0+\ell}$.
--
--   Then
--   $$(n+1)\,M_0\Bigl(\Bigl(\frac{2m}{u^2/(4n)}\Bigr)^{2m}+e^{-u^2/(4n)}+e^{-50n(u/n)^2}\Bigr)(\Sigma_1+\Sigma_2)\le e^{-4}.$$
--
--   This is the arithmetic that turns the bound of Step 4 of Theorem 9.2 (with $\beta=4m$ and $\mathcal L=\log(S/m)$) into a term of size at most $e^{-4}$, after division by $\binom nt$; $\Sigma_1,\Sigma_2$ stand for the second and third weighted defect sums of (6.9).
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 9.4, Step 4 of the proof of Theorem 9.2; arithmetic lemma of the formalization. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/EndpointComparison.lean#L793-L846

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

theorem term4_le {m : ℕ} {ℓ Ch H₀ Sg L M0 n u Sr1 Sr2 : ℝ} (hm1 : 1 ≤ m) (hM00 : 0 ≤ M0)
    (hM0 : M0 ≤ Real.exp (Ch * ℓ + m * L + 105 * m)) (hSg : Sg = m * Real.exp L) (hL : 200 ≤ L)
    (hmH : (Ch + 3) * ℓ + H₀ + 8 ≤ m) (hℓ : 0 ≤ ℓ) (_hn0 : 0 ≤ n)
    (hn1 : n + 1 ≤ Real.exp ℓ) (hu4 : u ^ 2 / (4 * n) = Sg / 4)
    (hS50 : 50 * n * (u / n) ^ 2 = 50 * Sg)
    (hSr10 : 0 ≤ Sr1) (hSr1 : Sr1 ≤ Real.exp (H₀ + ℓ)) (hSr20 : 0 ≤ Sr2)
    (hSr2 : Sr2 ≤ Real.exp (H₀ + ℓ)) :
    (n + 1) * (M0 * ((((2 * m : ℕ) : ℝ) / (u ^ 2 / (4 * n))) ^ (2 * m) +
      Real.exp (-(u ^ 2 / (4 * n))) + Real.exp (-(50 * n * (u / n) ^ 2)))) * (Sr1 + Sr2) ≤
      Real.exp (-4) := by sorry

end SymBoolFunc
