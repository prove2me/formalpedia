-- Prove2me | Theorems.hex_49.hex_50.Thm_BenchmarkTracking_Verification_phi_C2
-- name    : BenchmarkTracking.Verification.phi_C2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T06:28:41.734311+00:00
-- url     : https://prove2.me/theorems/4950f327-05ec-5a96-b80c-3cb47b539136
-- title:
--   $\varphi\in C^{2}(\mathbb{R}_+^2)$ (Lemma 3.4, smoothness part)
-- statement:
--   **Smoothness of $\varphi$** — the regularity half of Lemma 3.4.
--
--   Assume the standing assumptions of the model, $\rho>0$ and $\sigma_B\neq 0$, and let $B=(B^0,B^1,B^2)$ be a standard three-dimensional Brownian motion. For $(r,h)\in\mathbb R_+^2$ let
--
--   $$
--   \varphi(r,h)=-\beta\,\mathbb E\Big[\int_0^\infty e^{-\rho s-R^r_s}\,dG^h_s\Big],
--   $$
--
--   as in (3.13). Here $R^r$ is the reflected drifted Brownian motion (3.2) started at $r$, and $G^h$ is the regulator of the reflected process (3.14) started at $h$. Then
--
--   $$
--   \varphi\in C^{2}(\mathbb R_+^2),
--   $$
--
--   that is, $\varphi$ is twice continuously differentiable on the closed quadrant, with one-sided derivatives on the boundary.
--
--   This is the smoothness assertion $\varphi\in C^{2,2}(\mathbb R_+^2)$ of Lemma 3.4. The paper proves it through the representations (3.23), (3.27), (3.29), (3.31) and (3.32) of the partial derivatives, using the independence of $R^r$ and $G^h$ (Lemma 3.3) and the transition density of reflected Brownian motion. The finiteness half of Lemma 3.4 is proved separately in the reduction that imports this statement.
--
--   **Formalization Note** $C^2$ on the closed quadrant is `ContDiffOn ℝ 2` on `Ici 0 ×ˢ Ici 0` for the uncurried function; `phiRep` converts the expectation with `toReal`.
-- source:
--   Bo, Huang & Yu, Stochastic control problems with state reflections arising from relaxed benchmark tracking, arXiv:2302.08302v4, Lemma 3.4 (p. 10), smoothness assertion; proof pp. 10-11, eqs. (3.23)-(3.32)

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BenchmarkTracking.Verification

theorem phi_C2 {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hσB : M.sigmaB ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    ContDiffOn ℝ 2 (fun q : ℝ × ℝ => phiRep M ρ Pr B q.1 q.2) (Ici 0 ×ˢ Ici 0) := by sorry

end BenchmarkTracking.Verification
