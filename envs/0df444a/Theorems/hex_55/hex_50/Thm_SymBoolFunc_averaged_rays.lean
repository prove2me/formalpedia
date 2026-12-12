-- Prove2me | Theorems.hex_55.hex_50.Thm_SymBoolFunc_averaged_rays
-- name    : SymBoolFunc.averaged_rays
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:46:15.660291+00:00
-- url     : https://prove2.me/theorems/5550b96d-5811-59e4-bee8-e564e88074fa
-- title:
--   Lemma 7.3 (Averaged rays)
-- statement:
--   There is an absolute constant $C_G>0$ with the following property. Let $0<\tau\le1/16$, let $N\ge0$, and let $b_1,\dots,b_N$ be nonzero complex numbers (listed with repetition) with $|\log|b_j||\le\tau/4$. Let $A,B$ be real numbers such that for every $x$ with $|x|=1$ and every $s>0$, at most $As+B$ indices $j$ have $b_j/|b_j|$ within angular distance $s$ of $x$ (angular distance $|\arg((b_j/|b_j|)/x)|$). Put $R_0=e^{2\tau}$ and
--   $$G(z)=\sum_{j=1}^Ng(z,b_j),\qquad g(z,b)=\log\Bigl|\frac{R_0^2-\overline bz}{R_0(z-b)}\Bigr| .$$
--   Then for every $a_0>0$ with $a_0+4\tau<\pi$:
--   1. there is $\alpha\in[a_0,a_0+4\tau]$ such that, for every real $\rho$ with $|\rho|\le\tau$,
--   $$G(-e^{\rho+i\alpha})\le C_G(A\tau+B),\qquad G(-e^{\rho-i\alpha})\le C_G(A\tau+B),$$
--   and the points $-e^{\rho+i\alpha}$ and $-e^{\rho-i\alpha}$ differ from every $b_j$;
--   2. $G(z)\le C_G(A\tau+B)$ for every $z$ with $|z|=e^{\tau}$ or $|z|=e^{-\tau}$.
--
--   In the far-sector bound (Lemma 7.4) the $b_j$ are the poles of the retained generating function $R_v$ (the reciprocals of the retained roots), and the angular-count hypothesis comes from Proposition 5.8(c). The lemma selects the angle $\alpha$ of the two radial sides of the contour so that, via the Blaschke bound, $R_v$ is controlled on the whole contour.
--
--   **Formalization Note.** In Lean $g$ is `greenTerm R₀`; since division by zero and $\log 0$ are both $0$ in Lean, $g(b,b)$ is $0$ rather than $+\infty$, so the fact that the rays avoid the $b_j$ is stated explicitly. The paper's condition $[a_0,a_0+4\tau]\subset(0,\pi)$ appears as $a_0>0$ and $a_0+4\tau<\pi$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 7.3, Lemma 7.3 (lem:averaged-rays). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/AveragedRays.lean#L748-L901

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
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays

namespace SymBoolFunc

open Finset
open scoped ComplexConjugate Real

open MeasureTheory

theorem averaged_rays :
    ∃ CG : ℝ, 0 < CG ∧ ∀ (τ : ℝ), 0 < τ → τ ≤ 1 / 16 → ∀ (N : ℕ) (b : Fin N → ℂ),
      (∀ j, b j ≠ 0) → (∀ j, |Real.log ‖b j‖| ≤ τ / 4) → ∀ (A B : ℝ),
      (∀ x : ℂ, ‖x‖ = 1 → ∀ s : ℝ, 0 < s →
        ((Finset.univ.filter (fun j ↦ circDist (b j / ‖b j‖) x ≤ s)).card : ℝ) ≤ A * s + B) →
      ∀ a₀ : ℝ, 0 < a₀ → a₀ + 4 * τ < Real.pi →
      (∃ α ∈ Set.Icc a₀ (a₀ + 4 * τ), ∀ ρ : ℝ, |ρ| ≤ τ →
        (∑ j, greenTerm (Real.exp (2 * τ)) (-Complex.exp (ρ + α * Complex.I)) (b j) ≤
            CG * (A * τ + B) ∧
          ∑ j, greenTerm (Real.exp (2 * τ)) (-Complex.exp (ρ - α * Complex.I)) (b j) ≤
            CG * (A * τ + B)) ∧
          ∀ j, -Complex.exp (ρ + α * Complex.I) ≠ b j ∧
            -Complex.exp (ρ - α * Complex.I) ≠ b j) ∧
      ∀ z : ℂ, (‖z‖ = Real.exp τ ∨ ‖z‖ = Real.exp (-τ)) →
        ∑ j, greenTerm (Real.exp (2 * τ)) z (b j) ≤ CG * (A * τ + B) := by sorry

end SymBoolFunc
