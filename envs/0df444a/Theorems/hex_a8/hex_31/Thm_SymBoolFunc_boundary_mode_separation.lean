-- Prove2me | Theorems.hex_a8.hex_31.Thm_SymBoolFunc_boundary_mode_separation
-- name    : SymBoolFunc.boundary_mode_separation
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:51.925521+00:00
-- url     : https://prove2.me/theorems/a83132eb-2c38-5ebe-9120-7b0d3bad5fd1
-- title:
--   Proposition 6.6 (Separation of the outward modes)
-- statement:
--   Let $B\ge0$ be an integer, $v,\omega:\mathbb Z\to\mathbb C$ two-sided sequences and $H\ge1$ with
--   $$|v_k+\omega_k|\le H\qquad(1\le k\le B).$$
--   Assume:
--   - $P_v$ is the minimal polynomial of $v$, and all its roots $\lambda$ satisfy $e^{-\eta}\le|\lambda|\le e^{\eta}$;
--   - $\mathcal D\in\mathbb C[z]$ has $\mathcal D(0)=1$, degree $K$, all roots of modulus at least $e^{\sigma}$ with $0<\sigma\le1$, and $\mathcal D(\mathsf S)\omega=0$;
--   - $\widehat A\in\mathbb Z[z]$ satisfies $\widehat A(\mathsf S)v=0$, has degree $a\ge1$ and $\widehat A(0)\ne0$; put $h=\max(1,\log\|\widehat A\|_1)$;
--   - with $N=\bigl\lceil(4K\log4+2\log(2B)+4\log(12H)+12)/\sigma\bigr\rceil$, the conditions (6.5) hold:
--   $$\eta\le\frac\sigma{32},\qquad N+a\le B,\qquad 16^Ke^{-\sigma B}\le\frac12 .$$
--
--   Put $V=2He^h\sqrt{a(N+2)}\exp\bigl(\sigma(N+1)/8+64h/\sigma\bigr)$. Then
--   1. $|v_k|\le V$ for $0\le k\le B$;
--   2. for every integer $k\le B$,
--   $$|\omega_k|\;\le\;2V\sqrt{2B}\,4^K\,e^{-\sigma(B-k)/2}.$$
--
--   Applied to the filtered word $X=v+\omega$ on the agreement block, this yields parts (b), (c) and (e) of Proposition 6.7 (Heights).
--
--   **Formalization Note.** The manuscript also assumes $B\ge1$, $K\ge1$ and that $\mathcal D$ has distinct roots; none is needed. No sign condition on $\eta$ is imposed beyond the root condition.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 6.4, Proposition 6.6 (prop:boundary-mode-separation). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/Separation.lean#L524-L732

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

theorem boundary_mode_separation {B : ℕ} (v ω : ℤ → ℂ) {H : ℝ} (hH : 1 ≤ H)
    (hY : ∀ k : ℕ, 1 ≤ k → k ≤ B → ‖v k + ω k‖ ≤ H) {Pv : ℂ[X]}
    (hPv : IsMinimalPolynomial v Pv) {η σ : ℝ}
    (hroots : ∀ a ∈ Pv.roots, Real.exp (-η) ≤ ‖a‖ ∧ ‖a‖ ≤ Real.exp η)
    (D : ℂ[X]) (hD0 : D.coeff 0 = 1)
    (hDroots : ∀ a ∈ D.roots, Real.exp σ ≤ ‖a‖) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hω : TwoSidedPolynomialRecurrence ω D)
    (Ahat : ℤ[X]) (hA : TwoSidedPolynomialRecurrence v (Ahat.map (Int.castRingHom ℂ)))
    (ha : 1 ≤ Ahat.natDegree) (hA0 : Ahat.coeff 0 ≠ 0)
    (h₁ : η ≤ σ / 32) (h₂ : separationN D.natDegree B H σ + Ahat.natDegree ≤ B)
    (h₃ : 16 ^ D.natDegree * Real.exp (-σ * B) ≤ 1 / 2) :
    (∀ k : ℕ, k ≤ B →
      ‖v k‖ ≤ separationV H (intHeight Ahat) Ahat.natDegree
        (separationN D.natDegree B H σ) σ) ∧
    (∀ k : ℤ, k ≤ B →
      ‖ω k‖ ≤ 2 * separationV H (intHeight Ahat) Ahat.natDegree
        (separationN D.natDegree B H σ) σ * Real.sqrt (2 * B) * 4 ^ D.natDegree *
          Real.exp (-σ * (B - k) / 2)) := by sorry

end SymBoolFunc
