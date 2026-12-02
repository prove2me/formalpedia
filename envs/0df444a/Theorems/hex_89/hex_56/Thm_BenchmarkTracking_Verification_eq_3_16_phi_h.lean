-- Prove2me | Theorems.hex_89.hex_56.Thm_BenchmarkTracking_Verification_eq_3_16_phi_h
-- name    : BenchmarkTracking.Verification.eq_3_16_phi_h
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:34:26.947036+00:00
-- url     : https://prove2.me/theorems/8956538e-6eae-5597-9f32-5b4ebb028a42
-- title:
--   Lemma 3.4 (3.16): $\varphi_h(r,h)=\beta\,\mathbb E[e^{-\rho\eta_h-R^r_{\eta_h}}]$
-- statement:
--   **Lemma 3.4, formula (3.16) for $\varphi_h$**: the derivative of $\varphi$ in $h$ is the discounted value at the first time the benchmark-driven path reaches level $h$.
--
--   Assume the standing assumptions of the model, $\rho>0$ and $\sigma_B\neq0$, and let $B=(B^0,B^1,B^2)$ be a standard three-dimensional Brownian motion. For $(r,h)\in\mathbb R_+^2$ let
--
--   $$
--   \varphi(r,h)=-\beta\,\mathbb E\Big[\int_0^\infty e^{-\rho s-R^r_s}\,dG^h_s\Big]
--   $$
--
--   be the function (3.13). Here $R^r$ is the reflected drifted Brownian motion (3.2) started at $r$, and $G^h_s=0\vee\{\max_{l\le s}(\mu_B l+\sigma_B B^0_l)-h\}$ is the regulator of the reflected process (3.14) started at $h$. Let
--
--   $$
--   \eta_h=\inf\{s\ge0:\ \mu_B s+\sigma_B B^0_s=h\},\qquad \inf\emptyset=+\infty,
--   $$
--
--   be the first time the drifted Brownian motion $\mu_B s+\sigma_B B^0_s$ reaches level $h$. Then for all $r,h\ge0$ the partial derivative of $\varphi$ in $h$ (one-sided at $h=0$) exists and
--
--   $$
--   \varphi_h(r,h)=\beta\,\mathbb E\Big[e^{-\rho\eta_h-R^r_{\eta_h}}\,\mathbf 1_{\{\eta_h<\infty\}}\Big].
--   $$
--
--   This is the second formula of (3.16) in Lemma 3.4. It expresses $\varphi_h$ as an expectation evaluated at a hitting time, which is the representation used for the bounds on $\varphi_h$ and for the mixed derivative formula (3.18). At $h=0$ it gives back the Neumann condition $\varphi_h(r,0)=\beta e^{-r}$, because $\eta_0=0$ and $R^r_0=r$.
--
--   **Formalization Note** The partial derivative is `pd2₂ φ (Ici 0) r h`, the derivative of $h\mapsto\varphi(r,h)$ within $[0,\infty)$; it is two-sided for $h>0$. The paper writes $\mathbb E[e^{-\rho\eta_h-R^r_{\eta_h}}]$ with the convention $e^{-\infty}=0$; the Lean statement makes this explicit with the indicator of $\{\eta_h<\infty\}$, that is, of the event that the hitting set is nonempty. The expectation is a lower Lebesgue integral of a nonnegative extended real, converted to a real number.
-- source:
--   Bo, Huang & Yu, Stochastic control problems with state-reflections arising from relaxed benchmark tracking, arXiv:2302.08302v4, p. 10, Lemma 3.4, eq. (3.16) (formula for phi_h) with eta_h defined below (3.18); proof p. 13, eqs. (3.28)-(3.29)

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation
import Definitions.hex_0f.hex_f0.Def_BenchmarkTracking_Verification_PDE

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BenchmarkTracking.Verification

theorem eq_3_16_phi_h {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hσB : M.sigmaB ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    ∀ r h : ℝ, 0 ≤ r → 0 ≤ h →
      pd2₂ (phiRep M ρ Pr B) (Ici 0) r h =
        M.beta * (∫⁻ ω, {ω' | ∃ s : ℝ, 0 ≤ s ∧ M.muB * s + M.sigmaB * bm B 0 s ω' = h}.indicator
          (fun ω' => ENNReal.ofReal (Real.exp
            (-ρ * sInf {s : ℝ | 0 ≤ s ∧ M.muB * s + M.sigmaB * bm B 0 s ω' = h} -
              procR M ρ B r (sInf {s : ℝ | 0 ≤ s ∧ M.muB * s + M.sigmaB * bm B 0 s ω' = h}) ω')))
          ω ∂Pr).toReal := by sorry

end BenchmarkTracking.Verification
