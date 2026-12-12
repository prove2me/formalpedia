-- Prove2me | Theorems.hex_51.hex_23.Thm_SymBoolFunc_exterior_hermite
-- name    : SymBoolFunc.exterior_hermite
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:47:16.276735+00:00
-- url     : https://prove2.me/theorems/5123094f-fa36-5b5e-acc4-b59b011d6bef
-- title:
--   Hermite's exterior interpolation formula on the contour $\Gamma=\varphi(\partial R)$
-- statement:
--   Let $U\subseteq\mathbb C$ be open, $\varphi$ holomorphic on $U$, and $z,w\in\mathbb C$ such that the closed rectangle $\overline R=[\operatorname{Re}z,\operatorname{Re}w]\times[\operatorname{Im}z,\operatorname{Im}w]$ (intervals taken between the two endpoints in either order) lies in $U$. For a function $g$ write
--   $$\oint_{\partial R}g(\zeta)\,d\zeta=\int_{\operatorname{Re}z}^{\operatorname{Re}w}\!g(s+i\operatorname{Im}z)\,ds-\int_{\operatorname{Re}z}^{\operatorname{Re}w}\!g(s+i\operatorname{Im}w)\,ds+i\int_{\operatorname{Im}z}^{\operatorname{Im}w}\!g(\operatorname{Re}w+is)\,ds-i\int_{\operatorname{Im}z}^{\operatorname{Im}w}\!g(\operatorname{Re}z+is)\,ds,$$
--   and, for $\Gamma=\varphi(\partial R)$, define $\oint_\Gamma G(\xi)\,d\xi=\oint_{\partial R}G(\varphi(\zeta))\varphi'(\zeta)\,d\zeta$. A point $c\in\mathbb C$ is *inside* $\Gamma$ if there is $\zeta_c$ in the open rectangle ($\operatorname{Re}z<\operatorname{Re}\zeta_c<\operatorname{Re}w$, $\operatorname{Im}z<\operatorname{Im}\zeta_c<\operatorname{Im}w$) with $\varphi(\zeta_c)=c$ and $\varphi'(\zeta_c)\ne0$, such that $\varphi(\zeta)\ne c$ for every other $\zeta\in\overline R$. For a finite multiset $s$ of complex numbers put $\Omega_s(\xi)=\prod_{c\in s}(\xi-c)$ (with multiplicity).
--
--   Let $s$ be a finite multiset of complex numbers, each inside $\Gamma$, and let $\varpi,A,V,W\in\mathbb C[\xi]$ be polynomials such that
--   1. $\deg\varpi<|s|$ (size of $s$ with multiplicity);
--   2. $A=\varpi V+\Omega_sW$;
--   3. $V(\varphi(\zeta))\ne0$ for every $\zeta\in\overline R$.
--
--   Let $x\in\mathbb C$ be a point not on the image of the closed rectangle, i.e. $\varphi(\zeta)\ne x$ for all $\zeta\in\overline R$. Then
--   $$\varpi(x)=-\frac{\Omega_s(x)}{2\pi i}\oint_\Gamma\frac{A(\xi)}{V(\xi)\,\Omega_s(\xi)\,(\xi-x)}\,d\xi .$$
--
--   This is Hermite's interpolation formula (3.12) evaluated at a point outside the contour: $\varpi$ is the interpolant of $A/V$ at the zeros of $\Omega_s$. With $A=U_j$ and $V=\mathcal C^\sharp\Omega_{\rm out}$ it is equation (8.8) in Step 3 of the proof of Lemma 8.1, which leads to the interpolant bound (8.11).
--
--   **Formalization Note.** $\varphi'$ is `deriv φ`; the contour integral is `pullIntegral`, defined through the four edge integrals `rectIntegral`, and "inside" is the predicate `IsInsidePt`.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 3.6 (Hermite's interpolation formula (3.12)), in the exterior form (8.8) of Step 3 of the proof of Lemma 8.1. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RectangleResidues.lean#L656-L747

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
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues

namespace SymBoolFunc

open Complex Set intervalIntegral

open scoped Interval Real

section Hermite

variable {φ : ℂ → ℂ} {U : Set ℂ} {z w : ℂ}

open Polynomial in

theorem exterior_hermite (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) (hR : rectSet z w ⊆ U)
    {s : Multiset ℂ} (hs : ∀ c ∈ s, IsInsidePt φ z w c) {ϖ A V W : ℂ[X]}
    (hϖ : ϖ.natDegree < Multiset.card s) (hAV : A = ϖ * V + rootProd s * W)
    (hV : ∀ ζ ∈ rectSet z w, V.eval (φ ζ) ≠ 0) {x : ℂ} (hx : ∀ ζ ∈ rectSet z w, φ ζ ≠ x) :
    ϖ.eval x = -((rootProd s).eval x / (2 * π * I)) *
      pullIntegral φ (fun ξ ↦ A.eval ξ / (V.eval ξ * (rootProd s).eval ξ * (ξ - x))) z w := by sorry

end Hermite

end SymBoolFunc
