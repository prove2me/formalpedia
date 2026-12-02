-- Prove2me | Theorems.hex_c0.hex_c1.Thm_BenchmarkTracking_Verification_eq_3_21
-- name    : BenchmarkTracking.Verification.eq_3_21
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:10:39.917484+00:00
-- url     : https://prove2.me/theorems/c0c152fe-920b-5038-b9ba-486ac71864ac
-- title:
--   Representation (3.21): $\varphi(r,h)=-\beta\int_0^\infty \mathbb E[e^{-\rho s-R^r_s}]\,d\mathbb E[G^h_s]$
-- statement:
--   **Representation (3.21) of $\varphi$ through independence.**
--
--   Assume the standing assumptions of the model and $\rho>0$, and let $B=(B^0,B^1,B^2)$ be a standard three-dimensional Brownian motion. For $(r,h)\in\mathbb R_+^2$ let
--
--   $$
--   \varphi(r,h)=-\beta\,\mathbb E\Big[\int_0^\infty e^{-\rho s-R^r_s}\,dG^h_s\Big]
--   $$
--
--   be the function (3.13). Here $R^r$ is the reflected drifted Brownian motion (3.2), driven by $B^1$, and $G^h$ is the regulator of the reflected process (3.14), driven by $B^0$. Then
--
--   $$
--   \varphi(r,h)=-\beta\int_0^\infty \mathbb E\big[e^{-\rho s-R^r_s}\big]\;d\,\mathbb E\big[G^h_s\big].
--   $$
--
--   The right-hand side is a Lebesgue–Stieltjes integral of the deterministic function $s\mapsto\mathbb E[e^{-\rho s-R^r_s}]$ against the nondecreasing, continuous function $s\mapsto\mathbb E[G^h_s]$.
--
--   This identity rests on the independence of $R^r$ and $G^h$ (Lemma 3.3). It is the starting point of the proof of Lemma 3.4: it separates the two independent sources of randomness, so the partial derivatives of $\varphi$ can be computed from the law of $R^r$ alone.
--
--   **Formalization Note** The inner expectation is a `lintegral` and the mean regulator $t\mapsto\int G^h_t\,d\mathbb P$ is a Bochner integral. The outer integral is `stieltjesLIntegral`, which is $\infty$ unless the mean regulator is nondecreasing and right-continuous, so the statement includes these properties.
-- source:
--   Bo, Huang & Yu, Stochastic control problems with state-reflections arising from relaxed benchmark tracking, arXiv:2302.08302v4, p. 11, proof of Lemma 3.4, eq. (3.21) (with (3.22))

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BenchmarkTracking.Verification

theorem eq_3_21 {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    ∀ r h : ℝ, 0 ≤ r → 0 ≤ h →
      phiRep M ρ Pr B r h = -M.beta * (stieltjesLIntegral (fun t => ∫ ω, regG M B h t ω ∂Pr)
        (fun s => ∫⁻ ω, ENNReal.ofReal (Real.exp (-ρ * s - procR M ρ B r s ω)) ∂Pr)).toReal := by
  sorry

end BenchmarkTracking.Verification
