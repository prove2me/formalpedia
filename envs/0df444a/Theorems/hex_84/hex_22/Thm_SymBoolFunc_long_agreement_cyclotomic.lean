-- Prove2me | Theorems.hex_84.hex_22.Thm_SymBoolFunc_long_agreement_cyclotomic
-- name    : SymBoolFunc.long_agreement_cyclotomic
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:03.771187+00:00
-- url     : https://prove2.me/theorems/8422c66b-6ef4-5a69-a4b7-c754a00eb95e
-- title:
--   Corollary 5.6 (Long agreement is cyclotomic)
-- statement:
--   There is an absolute constant $C_V>0$ with the following property. Let $y=(y_k)_{k\in\mathbb Z}$ be a two-sided rational sequence whose minimal polynomial $P\in\mathbb Q[z]$ has degree $d\ge1$. Let $b\in\mathbb Z$ and let $N\ge0$ be an integer with
--   $$N\ge C_V\,d\log(2d)\,(\log6d)^3,$$
--   and suppose $y_{b+i}\in\{-1,1\}$ for $0\le i<N$. Then
--   1. $P\in\mathbb Z[z]$: there is $Q\in\mathbb Z[z]$ whose image in $\mathbb Q[z]$ is $P$;
--   2. $Q$ is a product of cyclotomic polynomials $\Phi_q$, $q\ge1$ (with multiplicities);
--   3. every complex root of $P$ is a root of unity.
--
--   If the recurrence agrees with signs on a block that is long compared with $d$, then by Lemma 5.4 and Voutier's form of Dobrowolski's bound the recurrence is periodic. This is the starting point of the long-agreement case in Section 10.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 5.3, Corollary 5.6. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RecurrenceArithmetic.lean#L913-L1011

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

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem long_agreement_cyclotomic :
    ∃ CV : ℝ, 0 < CV ∧ ∀ (y : ℤ → ℚ) (P : ℚ[X]), IsMinimalPolynomial y P → 1 ≤ P.natDegree →
      ∀ (b : ℤ) (N : ℕ),
        CV * P.natDegree * Real.log (2 * P.natDegree) * Real.log (6 * P.natDegree) ^ 3 ≤ N →
        (∀ i : ℕ, i < N → y (b + i) = 1 ∨ y (b + i) = -1) →
        ∃ Q : ℤ[X], Q.map (Int.castRingHom ℚ) = P ∧ IsCyclotomicProduct Q ∧
          ∀ z ∈ (P.map (algebraMap ℚ ℂ)).roots, ∃ q : ℕ, 0 < q ∧ z ^ q = 1 := by sorry

end SymBoolFunc
