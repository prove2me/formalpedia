-- Prove2me | Theorems.hex_8b.hex_f8.Thm_SymBoolFunc_endpoint_contradiction
-- name    : SymBoolFunc.endpoint_contradiction
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:46:47.825497+00:00
-- url     : https://prove2.me/theorems/8bf88123-7bde-55e1-a73f-7a70b6c97721
-- title:
--   The contradiction of Theorem 9.2 from the collected estimates
-- statement:
--   Throughout, $S$ is a standing profile (a nonconstant Boolean profile on $0,\dots,n$ with deficit at least $r=\lceil\Lambda_*^{2/3}n^{1/3}\ell^{2/3}\rceil$, $\ell=\log(n+3)$), $C$ is central-recurrence data (a rational two-sided sequence $y$ with minimal polynomial $P$ of degree $d$, Theorem 4.1), and $W$ is a working block: an integer $0\le t<n/2$ with $y_k=Z_k$ for $t<k<n-t$ and $u-1\ge u_0$, where $u=n-2t$ (hypothesis (W)). Write $\bar n=\lfloor n/2\rfloor$, $\kappa=u/n$, $S=u^2/n$, $w=u/u_0$, $q_t=t/(n-t)$, $\mathfrak e=Z_t-y_t$, and $\alpha_t$ for the defect angle, $(2\cos(\alpha_t/2))^n=\binom nt$. Let $\varepsilon_w=1/(10w)$, $\tau_s=\varepsilon_w\alpha_t/4$, $\eta_s=\tau_s/4$ and $\alpha_1=\alpha_t(1+\varepsilon_w)$. Let $F$ be a filter at threshold $\eta_s$ (Definition 6.2), with filtered word $X$, retained recurrence $v$, filtered defects $E=X-v$, $K$ removed roots, retained factor $P_{\rm ret}$ and polynomial $\mathcal D^\sharp$. Let $\alpha$ satisfy the conclusion of Lemma 7.4 for $F$ with the fixed constant $C_F$, $\tau=\tau_s$ and $\alpha_1$. Let $A=\sum_iA_iz^i$ be a short integer annihilator of $y$ (Lemma 5.1), $\|A\|_1=\sum_i|A_i|$, let $m\ge1$ be an integer, let $M=\lfloor\sqrt{n/r}\rfloor$, $\ell=\log(n+3)$, and let $c_1$ be the constant of Theorem 4.1. Assume:
--   1. (near-sector count) at most $m$ roots of $P_{\rm ret}$, counted with multiplicity, have angle below $\alpha$;
--   2. (geometry) $t\ge1$, $u\le n/128$, $u>8$, $t+\deg A<\bar n$, $0<\kappa\le1/128$, $w\ge1$, $M>0$, $\kappa\le c_1w/M$, and $1.99\kappa\le\alpha_t\le2.02\kappa$;
--   3. (heights) for some real $H_0$: $|X_k|\le e^\ell$ for $0\le k\le n$; $|E_{n-t-s}|\le e^{H_0-64\kappa s}$ for $1\le s<u$; each of the sums $\sum_{k\le t}q_t^{t-k}|E_k|$, $\sum_{n-t\le k\le n}q_t^{k-(n-t)}|E_k|$, $\sum_{t<k<n-t}q_t^{k-(n-t)}|E_k|$ is at most $e^{H_0}/\kappa$; $q_t\le e^{-2\kappa}$ and $q_t^{-1}\le e^{2.01\kappa}$; and $E_t=\mathfrak e+\omega$ with $|\omega|\le e^{H_0-64S}$;
--   4. (arithmetic) $C_h\ge0$ with $\log\|A\|_1\le C_h\ell$, and $A_0\mathfrak e$ is a nonzero integer;
--   5. (parameters) $(C_h+3)\ell+H_0+8\le m$, $(C_h+2)\ell+4\le\kappa m$, $m\,e^{200}\le S$, $K\le m$, $C_F\ge0$, $c_1>0$, and
--   $$C_h\ell+m\log\frac Sm+105m+4\le0.977\,\frac{S}{10w}-0.0505\,C_Fc_1M\ell ;$$
--   6. (filter) every complex polynomial $f$ with $\deg f<r$ and $\mathcal D^\sharp\mid\mathcal Bf$ has $\langle f,X\rangle=0$; and $23m<r\le n$.
--
--   Then these hypotheses are contradictory (the conclusion is False).
--
--   This packages the four-term split (9.8) and Steps 1–4 of the proof of Theorem 9.2 with the final inequality $1\le|A_0\mathfrak e|<1/2$. Theorem 9.2 follows by checking the hypotheses from Proposition 6.7, Corollary 5.2, Lemma 6.3(b) and the parameter inequalities.
--
--   **Formalization Note.** $C_F$ is `farConst`, a fixed choice of a constant for which Lemma 7.4 holds; "$\alpha$ satisfies the conclusion of Lemma 7.4" is `IsFarAngle farConst F W.tauS W.alphaOne α`.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 9.4, conclusion of the proof of Theorem 9.2 (thm:endpoint-comparison). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/EndpointComparison.lean#L1191-L1447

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

set_option maxHeartbeats 1600000 in
-- the contradiction assembles many facts and its elaboration exceeds the default budget

theorem endpoint_contradiction (F : FilterData C W W.etaS) {α : ℝ}
    (hαF : IsFarAngle farConst F W.tauS W.alphaOne α) (A : ShortAnnihilator C) {m : ℕ}
    (hNs : (F.Pret.roots.filter (fun a ↦ rootAngle a < α)).card ≤ m)
    (ht1 : 1 ≤ W.t) (hu128 : ((n - 2 * W.t : ℕ) : ℝ) ≤ n / 128) (hu8 : 8 < n - 2 * W.t)
    (hnb : W.t + A.Ac.natDegree < n / 2) (hκ0 : 0 < W.kappa) (hκ128 : W.kappa ≤ 1 / 128)
    (hw1 : 1 ≤ W.w) (hκhi : W.kappa ≤ cOne * W.w / scaleM Λs n)
    (hM0 : 0 < (scaleM Λs n : ℝ))
    (hαlo : 1.99 * W.kappa ≤ defectAngle n W.t) (hαhi : defectAngle n W.t ≤ 2.02 * W.kappa)
    {H₀ : ℝ} (hXb : ∀ k : ℕ, k ≤ n → ‖F.X k‖ ≤ Real.exp (ellOf n))
    (hEc1 : ∀ s : ℕ, 1 ≤ s → s < W.u →
      ‖F.E ((n : ℤ) - W.t - s)‖ ≤ Real.exp (H₀ - 64 * W.kappa * s))
    (hd1 : ∑ k ∈ range (W.t + 1), W.qt ^ (W.t - k) * ‖F.E k‖ ≤ Real.exp H₀ / W.kappa)
    (hd2 : ∑ k ∈ Icc (n - W.t) n, W.qt ^ (k - (n - W.t)) * ‖F.E k‖ ≤ Real.exp H₀ / W.kappa)
    (hd3 : ∑ k ∈ Ioo W.t (n - W.t), W.qt⁻¹ ^ (n - W.t - k) * ‖F.E k‖ ≤ Real.exp H₀ / W.kappa)
    (hqle : W.qt ≤ Real.exp (-2 * W.kappa)) (hqinv : W.qt⁻¹ ≤ Real.exp (2.01 * W.kappa))
    {ω : ℂ} (hEt : F.E W.t = W.e + ω) (hωt : ‖ω‖ ≤ Real.exp (H₀ - 64 * W.bigS))
    {Ch : ℝ} (hCh : 0 ≤ Ch) (hhA : Real.log (coeffL1Norm A.Ac) ≤ Ch * ellOf n)
    {mi : ℤ} (hmi0 : mi ≠ 0) (hA0e : (A.A.coeff 0 : ℂ) * W.e = mi)
    (hm1 : 1 ≤ m) (hmH : (Ch + 3) * ellOf n + H₀ + 8 ≤ m)
    (hκm : (Ch + 2) * ellOf n + 4 ≤ W.kappa * m) (hSgm : m * Real.exp 200 ≤ W.bigS)
    (hKm : F.K ≤ m)
    (hX3 : Ch * ellOf n + m * Real.log (W.bigS / m) + 105 * m + 4 ≤
      0.977 * (1 / (10 * W.w)) * W.bigS - 0.0505 * farConst * cOne * scaleM Λs n * ellOf n)
    (hCF : 0 ≤ farConst) (hc1 : 0 < cOne)
    (hfil : ∀ f : ℂ[X], f.degree < deficitScale Λs n → F.Dsharp ∣ binTransform n f →
      testPairing n f F.X = 0)
    (hrn : 23 * m < deficitScale Λs n) (hrnn : deficitScale Λs n ≤ n) : False := by sorry

end SymBoolFunc
