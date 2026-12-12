-- Prove2me | Theorems.hex_c4.hex_7e.Thm_SymBoolFunc_endpoint_comparison
-- name    : SymBoolFunc.endpoint_comparison
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:46:47.686276+00:00
-- url     : https://prove2.me/theorems/c47e15c6-af3c-515c-ab36-6af9dc04ba85
-- title:
--   Theorem 9.2 (Endpoint comparison)
-- statement:
--   Throughout, $S$ is a standing profile (a nonconstant Boolean profile on $0,\dots,n$ with deficit at least $r=\lceil\Lambda_*^{2/3}n^{1/3}\ell^{2/3}\rceil$, $\ell=\log(n+3)$), $C$ is central-recurrence data (a rational two-sided sequence $y$ with minimal polynomial $P$ of degree $d$, Theorem 4.1), and $W$ is a working block: an integer $0\le t<n/2$ with $y_k=Z_k$ for $t<k<n-t$ and $u-1\ge u_0$, where $u=n-2t$ (hypothesis (W)). Write $\bar n=\lfloor n/2\rfloor$, $\kappa=u/n$, $S=u^2/n$, $w=u/u_0$, $q_t=t/(n-t)$, $\mathfrak e=Z_t-y_t$, and $\alpha_t$ for the defect angle, $(2\cos(\alpha_t/2))^n=\binom nt$.
--
--   For large $\Lambda$ the following holds. Suppose the working block has a defect at $t$ (hypothesis (D): $y_t\ne Z_t$) and $u\le n/128$. Let $\varepsilon_w=1/(10w)$, $\tau_s=\varepsilon_w\alpha_t/4$, $\eta_s=\tau_s/4$ and $\alpha_1=\alpha_t(1+\varepsilon_w)$. Let $F$ be any filter at threshold $\eta_s$ (Definition 6.2), with retained factor $P_{\rm ret}$, and let $\alpha$ be any angle satisfying the conclusion of Lemma 7.4 for $F$ with the fixed constant $C_F$, $\tau=\tau_s$ and $\alpha_1$. Let $N_s$ be the number of near-sector roots, that is, roots of $P_{\rm ret}$ of angle below $\alpha$, counted with multiplicity. Then
--   $$N_s>m=\Bigl\lfloor\frac r{\sqrt\Lambda}\Bigr\rfloor .$$
--
--   In the short-agreement case (Section 10.1) the root count of Lemma 8.2 and the angular count give $N_s\le m$, so this theorem rules out a first defect with $u\le n/128$.
--
--   **Formalization Note.** "For large $\Lambda$" is `∀ᶠ Λs in atTop, ∀ᶠ n in atTop`, quantifying over all `Standing`, `CentralData` and `WorkingBlock`; $\Lambda=R/\ell$ is `scaleLam`. The conclusion is stated as $N_s\le m\Rightarrow$ False. $C_F$ is `farConst`, a fixed choice of a constant for which Lemma 7.4 holds, and the far-sector property of $\alpha$ is `IsFarAngle farConst F W.tauS W.alphaOne α`.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 9.4, Theorem 9.2 (thm:endpoint-comparison). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/EndpointComparison.lean#L1540-L1632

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

set_option maxHeartbeats 800000 in
-- the filters collect many facts from earlier sections

theorem endpoint_comparison :
    ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n) (C : CentralData S)
      (W : WorkingBlock C), W.HasDefect → (W.u : ℝ) ≤ n / 128 →
      ∀ (F : FilterData C W W.etaS) (α : ℝ), IsFarAngle farConst F W.tauS W.alphaOne α →
      (F.Pret.roots.filter (fun a ↦ rootAngle a < α)).card ≤ mEnd Λs n → False := by sorry

end SymBoolFunc
