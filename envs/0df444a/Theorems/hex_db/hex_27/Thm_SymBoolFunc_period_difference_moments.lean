-- Prove2me | Theorems.hex_db.hex_27.Thm_SymBoolFunc_period_difference_moments
-- name    : SymBoolFunc.period_difference_moments
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:11.760404+00:00
-- url     : https://prove2.me/theorems/db271138-646e-5492-b6f2-352f8d7a285e
-- title:
--   Vanishing moments of the period difference $Z_{i+Q}-Z_i$
-- statement:
--   Let $n,Q,r$ be natural numbers with $Q\le n$, and let $Z:\mathbb Z\to\mathbb C$. For $f\in\mathbb C[x]$ write $\langle f,Z\rangle=\sum_{k=0}^n(-1)^k\binom nkf(n-2k)Z_k$. Assume
--   $$\langle f,Z\rangle=0\qquad\text{for every }f\in\mathbb C[x]\text{ with }\deg f<r$$
--   (including $f=0$). Then for every polynomial $g\in\mathbb C[x]$ with $\deg g+Q<r$,
--   $$\sum_{i=0}^{n-Q}(-1)^i\binom{n-Q}{i}\,g(i)\,\bigl(Z_{i+Q}-Z_i\bigr)=0 .$$
--
--   That is, the period difference $Z'_i=Z_{i+Q}-Z_i$ has vanishing moments on the grid $0,\dots,n-Q$ through degree $r-Q-1$. In Section 10.2 ("The period difference") this is applied with $Q=Q_0$ to the sign word, and the elementary endpoint test then contradicts it.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 10.2, "The period difference" step of the long-agreement case. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/PeriodicAgreement.lean#L373-L482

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

theorem period_difference_moments {n Q r : ℕ} (hQ : Q ≤ n) {Z : ℤ → ℂ}
    (hvan : ∀ f : ℂ[X], f.degree < r → testPairing n f Z = 0) (g : ℂ[X])
    (hg : g.natDegree + Q < r) :
    ∑ i ∈ range (n - Q + 1), (-1 : ℂ) ^ i * ((n - Q).choose i : ℂ) * g.eval (i : ℂ) *
      (Z (i + Q) - Z i) = 0 := by sorry

end SymBoolFunc
