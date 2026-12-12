-- Prove2me | Theorems.hex_99.hex_50.Thm_SymBoolFunc_far_sector
-- name    : SymBoolFunc.far_sector
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:46:27.93598+00:00
-- url     : https://prove2.me/theorems/995068e9-362d-5339-be75-0ad6337d1589
-- title:
--   Lemma 7.4 (Far sector)
-- statement:
--   Throughout, $S$ is a standing profile (a nonconstant Boolean profile on $0,\dots,n$ with deficit at least $r=\lceil\Lambda_*^{2/3}n^{1/3}\ell^{2/3}\rceil$, $\ell=\log(n+3)$), $C$ is central-recurrence data (a rational two-sided sequence $y$ with minimal polynomial $P$ of degree $d$, Theorem 4.1), and $W$ is a working block: an integer $0\le t<n/2$ with $y_k=Z_k$ for $t<k<n-t$ and $u-1\ge u_0$, where $u=n-2t$ (hypothesis (W)). Write $\bar n=\lfloor n/2\rfloor$, $\kappa=u/n$, $S=u^2/n$, $w=u/u_0$, $q_t=t/(n-t)$, $\mathfrak e=Z_t-y_t$, and $\alpha_t$ for the defect angle, $(2\cos(\alpha_t/2))^n=\binom nt$.
--
--   There is an absolute constant $C_F>0$ such that the following holds for large $\Lambda$. Let $\eta$ be an admissible threshold, $c_\eta/M\le\eta\le\kappa/8$ (6.6), and let $F$ be a filter at threshold $\eta$ (Definition 6.2, which includes $u\le n/128$), with retained recurrence $v$ and retained factor $P_{\rm ret}$. Let $\tau,\alpha_1$ be real with $4\eta\le\tau$, $4\tau\le\alpha_1$ and $\alpha_1+4\tau\le1/16$. Then there is an angle $\alpha$ such that
--   1. $\alpha\in[\alpha_1,\alpha_1+4\tau]$;
--   2. no root of $P_{\rm ret}$ has angle exactly $\alpha$;
--   3. every complex polynomial (test) $f$ with $\deg f\le n\alpha_1^2/2$ satisfies, with $x_0=\frac43n\alpha$ and $v_{\rm near}$ the component of $v$ on the retained roots of angle below $\alpha$,
--   $$\bigl|\langle f,v\rangle-\langle f,v_{\rm near}\rangle\bigr|\le\bigl(2\cos(\alpha/2)\bigr)^n\,\|\mathcal Bf\|_{x_0}\,e^{n\tau^2/2+C_FM^2\ell\tau}.$$
--   Here $\langle f,a\rangle=\sum_{k=0}^n(-1)^k\binom nkf(n-2k)a_k$, $\|G\|_{x_0}=\max_{|x|\le x_0}|G(x)|$, $M=\lfloor\sqrt{n/r}\rfloor$ and $\ell=\log(n+3)$; the angle $\alpha$ does not depend on $f$.
--
--   The lemma bounds the part of a pairing coming from retained roots outside the sector of angle $\alpha$. It is used in the root count (Lemma 8.1) and in Step 3 of the endpoint comparison (Theorem 9.2), where the near component is cancelled by zeros of the transform.
--
--   **Formalization Note.** "For large $\Lambda$" is `∀ᶠ Λs in atTop, ∀ᶠ n in atTop`, quantifying over all `Standing`, `CentralData`, `WorkingBlock`, admissible `η` and `FilterData`. The three conclusions are packaged in `IsFarAngle C_F F τ α₁ α`.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 7.4, Lemma 7.4 (lem:far-sector), equation (7.5). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/FarSector.lean#L658-L777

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
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector

namespace SymBoolFunc

open Filter Polynomial Finset
open scoped Real Interval ComplexConjugate

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C}
  {η : ℝ}

open Complex in

theorem far_sector :
    ∃ CF : ℝ, 0 < CF ∧ ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n)
      (C : CentralData S) (W : WorkingBlock C) (η : ℝ), W.Admissible η →
      ∀ (F : FilterData C W η) (τ α₁ : ℝ), 4 * η ≤ τ → 4 * τ ≤ α₁ → α₁ + 4 * τ ≤ 1 / 16 →
        ∃ α, IsFarAngle CF F τ α₁ α := by sorry

end SymBoolFunc
