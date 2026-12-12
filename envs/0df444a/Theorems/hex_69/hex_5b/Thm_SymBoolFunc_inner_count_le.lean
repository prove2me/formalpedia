-- Prove2me | Theorems.hex_69.hex_5b.Thm_SymBoolFunc_inner_count_le
-- name    : SymBoolFunc.inner_count_le
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:11.228898+00:00
-- url     : https://prove2.me/theorems/695b81b6-b462-58bf-83e2-67bfaf5c1e87
-- title:
--   Steps 1–5 of Lemma 8.1: the number of inner roots is at most $4C_HM^2\ell^2/(n\tau\alpha_2)$
-- statement:
--   **Setting.** $\Lambda_*$ is a real parameter and $n\ge1$ an integer; $\ell=\log(n+3)$, $r=\lceil\Lambda_*^{2/3}n^{1/3}\ell^{2/3}\rceil$, $M=\lfloor\sqrt{n/r}\rfloor$, $R=r/M$ and $\Lambda=R/\ell$. A *standing configuration* $S$ is a nonconstant profile $F:\{0,\dots,n\}\to\{0,1\}$ of degree deficit at least $r$, with sign word $Z_k=2F(k)-1$ for $0\le k\le n$ (and $Z_k=0$ for other integers $k$). *Central data* $C$ (the conclusion of Theorem 4.1) consist of a two-sided rational sequence $y$ whose minimal polynomial $P\in\mathbb Q[z]$ has degree $d$ with $1\le d\le C_dM^2\ell$, and which agrees with $Z$ on a centered block of length at least $u_0=c_1M^2R$. A *working block* $W$ is an integer $t$ with $2t<n$ such that $y_k=Z_k$ for all $t<k<n-t$ and $u-1\ge u_0$, where $u=n-2t$; we put $\kappa=u/n$, $\sigma=128\kappa$, $w=u/u_0$ and $q_t=t/(n-t)$.
--
--   For a nonzero $\lambda\in\mathbb C$ write $\zeta_\lambda=\log(-\lambda)$ (principal branch, $\operatorname{Im}\zeta_\lambda\in(-\pi,\pi]$), so that $\lambda=-e^{\zeta_\lambda}$; the *angle* of $\lambda$ is $|\operatorname{Im}\zeta_\lambda|=|\arg(-\lambda)|$ and its *drift* is $|\operatorname{Re}\zeta_\lambda|=|\log|\lambda||$. The *coordinate* of $\lambda$ is $x_\lambda=n(1+\lambda)/(1-\lambda)$, and $\varphi(\zeta)=x_{-e^\zeta}=n(1-e^\zeta)/(1+e^\zeta)$ is the coordinate map. $\mathcal F$ is a filter at threshold $\eta$ (Definition 6.2; this presupposes $u\le n/128$ and $0<\eta\le\sigma/8$): the *removed* roots $\lambda_1,\dots,\lambda_K$ are the roots of $P$ of drift $>\eta$, listed with multiplicity, moved to pairwise distinct poles $\mu_i=-e^{\tau_i+i\operatorname{Im}\zeta_{\lambda_i}}$ with $\max(2|\rho_i|,\sigma)\le\tau_i\le2\max(2|\rho_i|,\sigma)$, where $|\rho_i|$ is the drift of $\lambda_i$; $\mathcal C(z)=\prod_i(1-z/\lambda_i)$, $\mathcal D(z)=\prod_i(1-z/\mu_i)$, $\mathcal C^\sharp(x)=\prod_i\frac{x-x_{\lambda_i}}{n-x_{\lambda_i}}$ and $\mathcal D^\sharp(x)=\prod_i\frac{x-x_{\mu_i}}{n-x_{\mu_i}}$. The *retained* roots are the distinct roots of $P$ of drift at most $\eta$; $P_{\rm ret}=\prod_{\lambda\text{ retained}}(z-\lambda)^{m_\lambda}$ is the retained factor ($m_\lambda$ the multiplicity in $P$), $v$ is the retained recurrence of Lemma 6.3(c), and $E_k=X_k-v_k$ are the filtered defects, where $X_k=\sum_{j}\phi_jZ_{k+j}$ is the filtered word. For a polynomial $f\in\mathbb C[x]$ and a sequence $a$, the test pairing is $\langle f,a\rangle=\sum_{k=0}^n(-1)^k\binom nk f(n-2k)\,a_k$, the generating function of $f$ is $\mathcal S_f(z)=\sum_{k=0}^n(-1)^k\binom nkf(n-2k)z^k$, and its binomial transform is $(\mathcal Bf)(x)=\sum_{k=0}^n\binom nk\bigl(\tfrac{n-x}{2n}\bigr)^k\bigl(\tfrac{n+x}{2n}\bigr)^{n-k}f(n-2k)$.
--
--   For a filter $\mathcal F$ and reals $C_F,\tau,\alpha_1,\alpha$, say that $\alpha$ is a *far angle* (the conclusion of Lemma 7.4) if $\alpha\in[\alpha_1,\alpha_1+4\tau]$, no root of $P_{\rm ret}$ has angle exactly $\alpha$, and every $f\in\mathbb C[x]$ with $\deg f\le n\alpha_1^2/2$ satisfies
--   $$|\langle f,v\rangle-\langle f,v_{\rm near}\rangle|\le(2\cos(\alpha/2))^n\,\|\mathcal Bf\|_{\frac43n\alpha}\,e^{n\tau^2/2+C_FM^2\ell\tau},$$
--   where $v_{\rm near}$ is the component of $v$ on the retained roots of angle below $\alpha$ and $\|G\|_{\rho}=\max_{|x|\le\rho}|G(x)|$. Let $\mathcal Z_{\rm in}=\mathcal Z_{\rm in}(\alpha,\theta)$ be the set of distinct retained roots $a$ of angle below $\alpha$ with $\zeta_a$ in the open rectangle $|\operatorname{Re}\zeta|<\eta$, $|\operatorname{Im}\zeta|<\theta$ (the *inner* roots), $k'=\sum_{a\in\mathcal Z_{\rm in}}m_a$ their number with multiplicity, $m'$ the number of roots of $P$, with multiplicity, among the retained roots of angle below $\alpha$, and $y_{\rm in}$ the component of $y$ on $\mathcal Z_{\rm in}$. Let $\mathcal R_*$ be the multiset of roots of $P$ of angle below $\alpha_2$ and drift at most $2\alpha_2$, and $N_*=|\mathcal R_*|$. $R$ denotes the rectangle with corners $-\eta-i\theta$ and $\eta+i\theta$, and $\partial R$ its boundary. Let $\alpha_t$ be the defect angle, $C_d$ the constant of Theorem 4.1, $C_K,C_E$ the constants of Proposition 6.7, $C_H$ the absolute constant of (5.2) in Corollary 5.3, and $H_0=C_EM\ell/w$.
--
--   **Statement.** Let $C_F,\tau,\alpha,\alpha_2,\theta,D_0$ be real. Assume:
--   1. $\alpha$ is a far angle for $(C_F,\mathcal F,\tau,\alpha_2-4\tau)$, and $\alpha_2-4\tau\le\alpha\le\alpha_2$;
--   2. $\tau>0$, $\theta>0$, $\eta\le\tau/4$, $\theta\le\alpha_2-8\tau$, $16\tau\le\alpha_2$, $\alpha_2\le2.02\kappa$, $\alpha_2\le1/16$, $\alpha_2\le\alpha_t$;
--   3. $\sigma\le1$, $8\tau\le\sigma\le4w\tau$, $w\ge1$, $t\ge1$;
--   4. separation: $(\tau/128)^{N_*}\le\prod_{a\in\mathcal R_*}|\zeta-\zeta_a|$ for all $\zeta\in\partial R$;
--   5. $m'+K<r$ and $m'+K\le n(\alpha_2-4\tau)^2/2$;
--   6. $N_*\le D_0$ and $64D_0\log(\alpha_2/\tau)\le n\tau\alpha_2$;
--   7. $K\le C_KM\ell/(\Lambda w)$;
--   8. the weighted sums of the filtered defects satisfy
--   $$\sum_{k=0}^{t}q_t^{\,t-k}|E_k|,\quad\sum_{k=n-t}^{n}q_t^{\,k-(n-t)}|E_k|,\quad\sum_{t<k<n-t}(q_t^{-1})^{\,n-t-k}|E_k|\ \le\ \frac{e^{H_0}}{\kappa},\qquad H_0=\frac{C_EM\ell}{w};$$
--   9. $8d<u$, $d\le C_dM^2\ell$, $1/n\le\kappa$, $\Lambda\ge1$, $16\Lambda M^2\ell\le n\alpha_2$, $4.5C_K+C_d+C_F+C_E+5\le\Lambda$, $M\ge1$, $M\tau\ge1$, $C_F\ge0$;
--   10. $d\log(4\sqrt d)\le C_HM^2\ell^2$ and $C_H>0$.
--
--   Then
--   $$k'\le\frac{4C_HM^2\ell^2}{n\tau\alpha_2}.$$
--
--   This is the bound on the inner roots obtained at the end of Step 5 of the proof of Lemma 8.1: the inner component of $y$ is at most $e^{-n\tau\alpha_2/4}$ on $2d-1$ consecutive central indices, and Corollary 5.3 converts this into the root count.
--
--   **Formalization Note.** The far-angle condition is `IsFarAngle`; $\mathcal Z_{\rm in}$ is `zoneIn`, $m'$ is the size of `nearRoots`, $\mathcal R_*$ is `sepRoots`; $C_K$, $C_E$, $C_d$, $C_H$ are the fixed constants `hgtCK`, `hgtCE`, `CDeg`, `CHank`, and $M,\ell,\Lambda$ are `scaleM`, `ellOf`, `scaleLam`. The separation is assumed with $h=\tau/128$ (the paper uses $h_*=\tau/512$).
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 8.1, Steps 1–5 of the proof of Lemma 8.1. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RootCount.lean#L172-L248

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

open Finset in

theorem inner_count_le (F : FilterData C W η) {CF τ α α₂ θ D₀ : ℝ}
    (hαF : IsFarAngle CF F τ (α₂ - 4 * τ) α) (hτ : 0 < τ) (hθ0 : 0 < θ) (hητ : η ≤ τ / 4)
    (hθα : θ ≤ α₂ - 8 * τ) (h16 : 16 * τ ≤ α₂) (hαα : α ≤ α₂) (hα₁α : α₂ - 4 * τ ≤ α)
    (hα₂κ : α₂ ≤ 2.02 * W.kappa) (hα₂1 : α₂ ≤ 1 / 16) (hαt : α₂ ≤ defectAngle n W.t)
    (hσ1 : W.sigma ≤ 1) (hσ8 : 8 * τ ≤ W.sigma) (hσw : W.sigma ≤ 4 * W.w * τ) (hw1 : 1 ≤ W.w)
    (ht1 : 1 ≤ W.t)
    (hsep : ∀ ζ ∈ rectBdry ⟨-η, -θ⟩ ⟨η, θ⟩, (τ / 128) ^ Multiset.card (sepRoots C.Pc α₂) ≤
      ((sepRoots C.Pc α₂).map fun a ↦ ‖ζ - rootZeta a‖).prod)
    (hDr : Multiset.card (nearRoots F α) + F.K < deficitScale Λs n)
    (hDα : ((Multiset.card (nearRoots F α) + F.K : ℕ) : ℝ) ≤ n * (α₂ - 4 * τ) ^ 2 / 2)
    (hSep : (Multiset.card (sepRoots C.Pc α₂) : ℝ) ≤ D₀)
    (hCL : 64 * D₀ * Real.log (α₂ / τ) ≤ n * τ * α₂)
    (hK : (F.K : ℝ) ≤ hgtCK * scaleM Λs n * ellOf n / (scaleLam Λs n * W.w))
    (hd1 : ∑ k ∈ range (W.t + 1), W.qt ^ (W.t - k) * ‖F.E k‖ ≤
      Real.exp (hgtCE * scaleM Λs n * ellOf n / W.w) / W.kappa)
    (hd2 : ∑ k ∈ Icc (n - W.t) n, W.qt ^ (k - (n - W.t)) * ‖F.E k‖ ≤
      Real.exp (hgtCE * scaleM Λs n * ellOf n / W.w) / W.kappa)
    (hd3 : ∑ k ∈ Ioo W.t (n - W.t), W.qt⁻¹ ^ (n - W.t - k) * ‖F.E k‖ ≤
      Real.exp (hgtCE * scaleM Λs n * ellOf n / W.w) / W.kappa)
    (h8d : 8 * C.d < n - 2 * W.t) (hdle : (C.d : ℝ) ≤ CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n)
    (hκn : 1 / (n : ℝ) ≤ W.kappa) (hlam1 : 1 ≤ scaleLam Λs n)
    (hscale : 16 * scaleLam Λs n * (scaleM Λs n : ℝ) ^ 2 * ellOf n ≤ n * α₂)
    (hΛC : 4.5 * hgtCK + CDeg + CF + hgtCE + 5 ≤ scaleLam Λs n)
    (hM1 : 1 ≤ (scaleM Λs n : ℝ)) (hMτ : 1 ≤ (scaleM Λs n : ℝ) * τ) (hCF : 0 ≤ CF)
    (hHC : (C.d : ℝ) * Real.log (4 * Real.sqrt C.d) ≤
      CHank * (scaleM Λs n : ℝ) ^ 2 * ellOf n ^ 2) (hCH : 0 < CHank) :
    ((∑ a ∈ zoneIn F α θ, C.Pc.rootMultiplicity a : ℕ) : ℝ) ≤
      4 * CHank * (scaleM Λs n : ℝ) ^ 2 * ellOf n ^ 2 / (n * τ * α₂) := by sorry

end SymBoolFunc
