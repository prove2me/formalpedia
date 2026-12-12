-- Prove2me | Theorems.hex_cd.hex_c3.Thm_SymBoolFunc_const_of_periodic_agreement
-- name    : SymBoolFunc.const_of_periodic_agreement
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:11.694547+00:00
-- url     : https://prove2.me/theorems/cdc34d6c-09bc-5f8b-bd7d-d9b770003a64
-- title:
--   Full agreement with a periodic sequence forces a constant sign word
-- statement:
--   Let $n,Q,r$ be natural numbers with $n>0$, $0<Q\le n+1$ and $Q\le r$, and let $y,Z:\mathbb Z\to\mathbb C$. For $f\in\mathbb C[x]$ write $\langle f,Z\rangle=\sum_{k=0}^n(-1)^k\binom nkf(n-2k)Z_k$. Assume
--   1. $y$ is $Q$-periodic: $y_{k+Q}=y_k$ for all $k\in\mathbb Z$;
--   2. $y_k=Z_k$ for $0\le k\le n$;
--   3. $\langle f,Z\rangle=0$ for every $f\in\mathbb C[x]$ with $\deg f<r$.
--
--   Then
--   $$Z_k=Z_0\qquad\text{for all }0\le k\le n .$$
--
--   In Section 10.2 ("Full agreement is impossible") this rules out full agreement in the long-agreement case: the sign word of a nonconstant profile is not constant.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 10.2, "Full agreement is impossible" step of the long-agreement case. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/PeriodicAgreement.lean#L576-L658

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

open Filter Polynomial Finset

theorem const_of_periodic_agreement {n Q r : ℕ} (hn : 0 < n) (hQ : 0 < Q) (hQn : Q ≤ n + 1)
    (hQr : Q ≤ r) {y Z : ℤ → ℂ} (hper : ∀ k, y (k + Q) = y k)
    (hagree : ∀ k : ℕ, k ≤ n → y k = Z k)
    (hvan : ∀ f : ℂ[X], f.degree < r → testPairing n f Z = 0) :
    ∀ k : ℕ, k ≤ n → Z k = Z 0 := by sorry

end SymBoolFunc
