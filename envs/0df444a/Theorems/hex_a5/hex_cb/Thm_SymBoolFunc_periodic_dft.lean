-- Prove2me | Theorems.hex_a5.hex_cb.Thm_SymBoolFunc_periodic_dft
-- name    : SymBoolFunc.periodic_dft
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:11.147654+00:00
-- url     : https://prove2.me/theorems/a5cb046c-f2d9-5e39-9d94-52d7f6477641
-- title:
--   Discrete Fourier expansion of a $Q$-periodic sequence
-- statement:
--   Let $Q\ge1$ and let $y:\mathbb Z\to\mathbb C$ be $Q$-periodic, $y_{k+Q}=y_k$ for all $k\in\mathbb Z$. Then there are coefficients $c_0,c_1,\dots\in\mathbb C$ such that for every natural number $k$
--   $$y_k=\sum_{j=0}^{Q-1}c_j\,\bigl(e^{2\pi i/Q}\bigr)^{jk}.$$
--
--   This is the expansion $y_k=\sum_\zeta c_\zeta\zeta^k$ over the $Q$-th roots of unity used in Section 10.2 ("Full agreement is impossible").
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, auxiliary lemma of the Lean formalization, used in Section 10.2 ("Full agreement is impossible"). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/PeriodicAgreement.lean#L499-L559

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

theorem periodic_dft {y : ℤ → ℂ} {Q : ℕ} (hQ : 0 < Q) (hper : ∀ k, y (k + Q) = y k) :
    ∃ c : ℕ → ℂ, ∀ k : ℕ, y k = ∑ j ∈ range Q,
      c j * (Complex.exp (2 * Real.pi * Complex.I / Q) ^ j) ^ k := by sorry

end SymBoolFunc
