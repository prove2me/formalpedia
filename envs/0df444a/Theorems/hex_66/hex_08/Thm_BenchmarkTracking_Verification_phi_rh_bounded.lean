-- Prove2me | Theorems.hex_66.hex_08.Thm_BenchmarkTracking_Verification_phi_rh_bounded
-- name    : BenchmarkTracking.Verification.phi_rh_bounded
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T06:00:25.325154+00:00
-- url     : https://prove2.me/theorems/660801ae-4f58-526a-8991-01975d057477
-- title:
--   $|\varphi_{rh}| \le \beta$ on $\mathbb{R}_+^2$ (from (3.32))
-- statement:
--   **Boundedness of the mixed derivative $\varphi_{rh}$** (consequence of the representation (3.32) in the proof of Lemma 3.4).
--
--   Assume the standing assumptions of the model, $\rho>0$ and $\sigma_B\neq 0$, and let $B=(B^0,B^1,B^2)$ be a standard three-dimensional Brownian motion on a probability space $(\Omega,\mathcal F,\mathbb P)$. Let $R^r$ be the reflected drifted Brownian motion (3.2) started at $r\ge 0$ and $G^h$ the regulator of the reflected process (3.14) started at $h\ge 0$, and let
--
--   $$
--   \varphi(r,h) = -\beta\,\mathbb E\Big[\int_0^\infty e^{-\rho s - R^r_s}\,dG^h_s\Big],\qquad (r,h)\in\mathbb R_+^2,
--   $$
--
--   be the function (3.13). Then the mixed second partial derivative $\varphi_{rh}$ (taken one-sidedly on the boundary of the closed quadrant) satisfies
--
--   $$
--   |\varphi_{rh}(r,h)| \le \beta \qquad \text{for all } (r,h)\in\mathbb R_+^2 .
--   $$
--
--   The paper obtains, in (3.32),
--
--   $$
--   \varphi_{rh}(r,h) = -\beta\,\mathbb E\big[e^{-\rho\eta_h - R^r_{\eta_h}}\mathbf 1_{\{\eta_h<\tau_r\}}\big],
--   $$
--
--   where $\eta_h$ is the first hitting time of $0$ by the process (3.14) started at $h$, and $\tau_r$ is a stopping time; the integrand lies in $[0,1]$. The bound is what the paper uses on p. 17 ("$\varphi_{rh}$ is also bounded by applying (3.32) in Lemma 3.4") to show that $\psi=\varphi+\xi$ is bounded on $\mathbb R_+^2$, which feeds the verification argument of Theorem 3.1.
--
--   **Formalization Note** $\varphi_{rh}$ is `phiRH`, the derivative in $h$ (within $[0,\infty)$) of the derivative in $r$ (within $[0,\infty)$) of `phiRep`.
-- source:
--   Bo, Huang & Yu, Stochastic control problems with state reflections arising from relaxed benchmark tracking, arXiv:2302.08302v4, p. 11, eq. (3.32) in the proof of Lemma 3.4; used on p. 17 (boundedness of psi in the proof of Theorem 3.1)

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BenchmarkTracking.Verification

theorem phi_rh_bounded {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hσB : M.sigmaB ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    ∀ r h : ℝ, 0 ≤ r → 0 ≤ h → |phiRH M ρ Pr B r h| ≤ M.beta := by sorry

end BenchmarkTracking.Verification
