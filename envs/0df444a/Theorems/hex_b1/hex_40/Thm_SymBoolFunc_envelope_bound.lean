-- Prove2me | Theorems.hex_b1.hex_40.Thm_SymBoolFunc_envelope_bound
-- name    : SymBoolFunc.envelope_bound
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:52.004287+00:00
-- url     : https://prove2.me/theorems/b1407f12-77ff-5b17-82a5-8649aec787cc
-- title:
--   Prediction envelope for a recurrence bounded on a block
-- statement:
--   Let $y:\mathbb Z\to\mathbb C$ be a two-sided sequence and $P\in\mathbb C[z]$ a monic polynomial with $P(\mathsf S)y=0$. Let $\eta\ge0$ and assume every root $\lambda$ of $P$ satisfies $e^{-\eta}\le|\lambda|\le e^{\eta}$. Let $\widehat A\in\mathbb Z[z]$ with $P\mid\widehat A$ in $\mathbb C[z]$, of degree $a\ge1$ and $\widehat A(0)\ne0$, and put $h=\max(1,\log\|\widehat A\|_1)$. Let $U\ge a$ be an integer and $V_0\ge0$ with $|y_k|\le V_0$ for $1\le k\le U$. For $m\in\mathbb Z$ let $b(m)=\max(1-m,0)+\max(m-U,0)$ be the distance of $m$ from the block $\{1,\dots,U\}$. Then for every $m\in\mathbb Z$,
--   $$|y_m|\;\le\;V_0\sqrt{a\,(b(m)+1)}\,\exp\Bigl(h+\eta\, b(m)+2\sqrt{2h\,b(m)}\Bigr).$$
--
--   This packages Lemma 6.1 (Prediction) into a single envelope valid at all integers, inside and outside the block. It is used in the proof of Proposition 6.6 (for $\tilde v=\Theta(\mathsf S)v$ on $1,\dots,U$, $U=B-N$) and of Proposition 6.7(c) (for the retained recurrence outside $I$).
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Sections 6.4–6.5, consequence of Lemma 6.1 used in the proofs of Propositions 6.6 and 6.7; auxiliary lemma of the Lean formalization. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/Separation.lean#L322-L373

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

theorem envelope_bound {y : ℤ → ℂ} {P : ℂ[X]} (hPm : P.Monic)
    (hyP : TwoSidedPolynomialRecurrence y P) {η : ℝ} (hη : 0 ≤ η)
    (hroots : ∀ a ∈ P.roots, Real.exp (-η) ≤ ‖a‖ ∧ ‖a‖ ≤ Real.exp η)
    (Ahat : ℤ[X]) (hPA : P ∣ Ahat.map (Int.castRingHom ℂ)) (ha : 1 ≤ Ahat.natDegree)
    (hA0 : Ahat.coeff 0 ≠ 0) {U : ℕ} (hU : Ahat.natDegree ≤ U) {V₀ : ℝ} (hV₀ : 0 ≤ V₀)
    (hblock : ∀ k : ℤ, 1 ≤ k → k ≤ U → ‖y k‖ ≤ V₀) (m : ℤ) :
    ‖y m‖ ≤ predEnvelope V₀ Ahat.natDegree (intHeight Ahat) η (blockDist U m) := by sorry

end SymBoolFunc
