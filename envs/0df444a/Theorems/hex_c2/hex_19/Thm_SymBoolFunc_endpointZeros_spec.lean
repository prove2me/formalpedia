-- Prove2me | Theorems.hex_c2.hex_19.Thm_SymBoolFunc_endpointZeros_spec
-- name    : SymBoolFunc.endpointZeros_spec
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:47:16.461871+00:00
-- url     : https://prove2.me/theorems/c21992b2-6ddb-5bde-917a-f84b66432e6d
-- title:
--   The zeros of $Q$ are far from $u$, with the factor bound on $|x|\le15.5u$
-- statement:
--   Throughout, $S$ is a standing profile (a nonconstant Boolean profile on $0,\dots,n$ with deficit at least $r=\lceil\Lambda_*^{2/3}n^{1/3}\ell^{2/3}\rceil$, $\ell=\log(n+3)$), $C$ is central-recurrence data (a rational two-sided sequence $y$ with minimal polynomial $P$ of degree $d$, Theorem 4.1), and $W$ is a working block: an integer $0\le t<n/2$ with $y_k=Z_k$ for $t<k<n-t$ and $u-1\ge u_0$, where $u=n-2t$ (hypothesis (W)). Write $\bar n=\lfloor n/2\rfloor$, $\kappa=u/n$, $S=u^2/n$, $w=u/u_0$, $q_t=t/(n-t)$, $\mathfrak e=Z_t-y_t$, and $\alpha_t$ for the defect angle, $(2\cos(\alpha_t/2))^n=\binom nt$. $F$ is a filter at threshold $\eta$ (Definition 6.2; it includes $u\le n/128$), with filtered word $X$, retained recurrence $v$, filtered defects $E=X-v$, number $K$ of removed roots, retained factor $P_{\rm ret}$ of $P$, and polynomial $\mathcal D^\sharp$. Let $\alpha\ge0$ be real and $m\ge0$ an integer, and let $\sigma=128\kappa$ be the filter scale. Let $\mathcal Z$ be the multiset consisting of
--   - the point $-u$ with multiplicity $4m$,
--   - the coordinates $x(\lambda)=n(1+\lambda)/(1-\lambda)$ of the roots $\lambda$ of $P_{\rm ret}$ with angle below $\alpha$, with multiplicity, and
--   - the coordinates $x(\mu_i)$ of the $K$ moved poles $\mu_i$ of the filter.
--
--   Assume $u\ge1$, $\sigma\le1$, $0.52\,n\eta\le u/8$, $\eta+\alpha\le1/5$, and
--   $$n\,\frac{\eta+\alpha}2\Bigl(1+\Bigl(\frac{\eta+\alpha}2\Bigr)^2\Bigr)\le\frac54u.$$
--   Then for every $\zeta\in\mathcal Z$:
--   1. $|u-\zeta|\ge\frac78u$;
--   2. $|x-\zeta|\le20\,|u-\zeta|$ for every complex $x$ with $|x|\le15.5u$.
--
--   These are the zeros of the polynomial $Q$ of Section 9.3 (with $\beta=4m$): every zero of $Q$ is at distance at least $7u/8$ from $u$, and $|Q(x)|\le20^{B_Q}$ on $|x|\le15.5u$. The lemma supplies the hypotheses on $Z$ used in Steps 2–4 of Theorem 9.2.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 9.3, properties of the zeros of $Q$ in 'Approximating the annihilator with prescribed zeros'. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/EndpointComparison.lean#L534-L613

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

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

variable {W : WorkingBlock C} {η : ℝ}

theorem endpointZeros_spec (F : FilterData C W η) {α : ℝ} (m : ℕ)
    (hu1 : 1 ≤ n - 2 * W.t) (hσ1 : W.sigma ≤ 1)
    (hη : 0.52 * n * η ≤ ((n - 2 * W.t : ℕ) : ℝ) / 8)
    (hcoord : n * ((η + α) / 2) * (1 + ((η + α) / 2) ^ 2) ≤ 5 / 4 * ((n - 2 * W.t : ℕ) : ℝ))
    (hηα : η + α ≤ 1 / 5) (_hα0 : 0 ≤ α) :
    (∀ ζ ∈ endpointZeros F α m,
      7 / 8 * ((n - 2 * W.t : ℕ) : ℝ) ≤ ‖((((n - 2 * W.t : ℕ) : ℝ)) : ℂ) - ζ‖) ∧
    (∀ ζ ∈ endpointZeros F α m, ∀ x : ℂ, ‖x‖ ≤ 31 / 2 * ((n - 2 * W.t : ℕ) : ℝ) →
      ‖x - ζ‖ ≤ 20 * ‖((((n - 2 * W.t : ℕ) : ℝ)) : ℂ) - ζ‖) := by sorry

end SymBoolFunc
