-- Prove2me | Theorems.hex_95.hex_30.Thm_SymBoolFunc_root_count
-- name    : SymBoolFunc.root_count
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:25.876413+00:00
-- url     : https://prove2.me/theorems/9530fe1a-c28d-5e21-8efb-55a3df2ba5fe
-- title:
--   Lemma 8.1 (Root count)
-- statement:
--   **Setting.** $\Lambda_*$ is a real parameter and $n\ge1$ an integer; $\ell=\log(n+3)$, $r=\lceil\Lambda_*^{2/3}n^{1/3}\ell^{2/3}\rceil$, $M=\lfloor\sqrt{n/r}\rfloor$, $R=r/M$ and $\Lambda=R/\ell$. A *standing configuration* $S$ is a nonconstant profile $F:\{0,\dots,n\}\to\{0,1\}$ of degree deficit at least $r$, with sign word $Z_k=2F(k)-1$ for $0\le k\le n$ (and $Z_k=0$ for other integers $k$). *Central data* $C$ (the conclusion of Theorem 4.1) consist of a two-sided rational sequence $y$ whose minimal polynomial $P\in\mathbb Q[z]$ has degree $d$ with $1\le d\le C_dM^2\ell$, and which agrees with $Z$ on a centered block of length at least $u_0=c_1M^2R$. A *working block* $W$ is an integer $t$ with $2t<n$ such that $y_k=Z_k$ for all $t<k<n-t$ and $u-1\ge u_0$, where $u=n-2t$; we put $\kappa=u/n$, $\sigma=128\kappa$, $w=u/u_0$ and $q_t=t/(n-t)$. For a nonzero $\lambda\in\mathbb C$ its *angle* is $|\arg(-\lambda)|$ and its *drift* is $|\log|\lambda||$. Let $N_{\rm all}(\theta)$ be the number of roots of $P$, with multiplicity, of angle below $\theta$, let $T=\sum_i|\log|\lambda_i||$ be the total drift of the roots of $P$ (with multiplicity), let $\alpha_t$ be the defect angle (Definition 3.5), and let $C_H$ be the absolute constant of (5.2) in Corollary 5.3.
--
--   **Statement.** There is an absolute constant $C_L>0$ such that, for large $\Lambda$, the following holds for every standing configuration $S$, central data $C$ and working block $W$ with $u\le n/128$. Let $\tau,\alpha_2$ be real with $\tau\ge1/M$ and $16\tau\le\alpha_2\le\alpha_t$, put $D_0=N_{\rm all}(\alpha_2)+8T/\tau$, and suppose
--   $$D_0<r\qquad\text{and}\qquad C_L\,D_0\log\frac{\alpha_2}{\tau}\le n\tau\alpha_2 .$$
--   Then the number of roots of $P$ of angle at most $\alpha_2-16\tau$, counted with multiplicity, is at most
--   $$\frac{4C_HM^2\ell^2}{n\tau\alpha_2}+\frac{8T}{\tau}.$$
--
--   The root count is used to prove Lemma 8.2 (Roots near $-1$), and, in the long-agreement case of Section 10.2, with $\alpha_2=1/128$ and $\tau=1/3072$ to show that $P$ has no root within angle $1/384$ of $-1$.
--
--   **Formalization Note.** "For large $\Lambda$" is expressed as `∀ᶠ Λs in atTop, ∀ᶠ n in atTop`: there is $\Lambda_0$ such that for every $\Lambda_*\ge\Lambda_0$ there is $n_0(\Lambda_*)$ such that the statement holds for all $n\ge n_0$. Standing configurations, central data and working blocks are the structures `Standing`, `CentralData` and `WorkingBlock`. $C_H$ is the fixed constant `CHank`, $N_{\rm all}$ is `Nall`, $T$ is `totalDrift`.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 8.1, Lemma 8.1 (lem:root-count), equations (8.1) and (8.2). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RootCount.lean#L254-L396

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
import Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues
import Definitions.hex_b1.hex_b1.Def_SymBoolFunc_RootCountPairing
import Definitions.hex_c4.hex_c8.Def_SymBoolFunc_RootCountFactors
import Definitions.hex_38.hex_a8.Def_SymBoolFunc_RootCountContour
import Definitions.hex_44.hex_2b.Def_SymBoolFunc_RootCountCore

namespace SymBoolFunc

open Filter Polynomial

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

theorem root_count :
    ∃ CL : ℝ, 0 < CL ∧ ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n)
      (C : CentralData S) (W : WorkingBlock C), (W.u : ℝ) ≤ n / 128 →
      ∀ τ α₂ : ℝ, 1 / (scaleM Λs n : ℝ) ≤ τ → 16 * τ ≤ α₂ → α₂ ≤ defectAngle n W.t →
      (Nall C.Pc α₂ : ℝ) + 8 * totalDrift C.Pc / τ < deficitScale Λs n →
      CL * ((Nall C.Pc α₂ : ℝ) + 8 * totalDrift C.Pc / τ) * Real.log (α₂ / τ) ≤
        n * τ * α₂ →
      ((C.Pc.roots.filter (fun a ↦ rootAngle a ≤ α₂ - 16 * τ)).card : ℝ) ≤
        4 * CHank * (scaleM Λs n : ℝ) ^ 2 * ellOf n ^ 2 / (n * τ * α₂) +
          8 * totalDrift C.Pc / τ := by sorry

end SymBoolFunc
