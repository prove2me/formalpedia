-- Prove2me | Theorems.hex_78.hex_66.Thm_BenchmarkTracking_Verification_phi_neumann_r
-- name    : BenchmarkTracking.Verification.phi_neumann_r
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:49:43.834747+00:00
-- url     : https://prove2.me/theorems/7866d190-5cb0-51a1-a6db-3391e1503dfc
-- title:
--   Neumann condition $\varphi_r(0,h)=0$
-- statement:
--   **Neumann condition of $\varphi$ in $r$**: the boundary condition $\varphi_r(0,h)=0$ of the Neumann problem (3.15).
--
--   Assume the standing assumptions of the model, $\rho>0$ and $\sigma_B\neq0$, and let $B=(B^0,B^1,B^2)$ be a standard three-dimensional Brownian motion. For $(r,h)\in\mathbb R_+^2$ let
--
--   $$
--   \varphi(r,h)=-\beta\,\mathbb E\Big[\int_0^\infty e^{-\rho s-R^r_s}\,dG^h_s\Big]
--   $$
--
--   be the function (3.13). Here $R^r_s=r+(\alpha^2/2-\rho)s+\alpha B^1_s+L^r_s$ is the drifted Brownian motion reflected at $0$ and started at $r$, (3.2), and $G^h$ is the regulator of (3.14). Then for every $h\ge0$ the one-sided partial derivative of $\varphi$ in $r$ at $r=0$ exists and
--
--   $$
--   \varphi_r(0,h)=0 .
--   $$
--
--   This is the reflection boundary condition of the Neumann problem (3.15). The paper states it at the start of the proof of Lemma 3.3, as a consequence of Lemma 3.4.
--
--   **Formalization Note** The partial derivative is `pd2₁ φ (Ici 0) 0 h`, the derivative of $r\mapsto\varphi(r,h)$ within $[0,\infty)$ at $0$, so it is one-sided.
-- source:
--   Bo, Huang & Yu, Stochastic control problems with state-reflections arising from relaxed benchmark tracking, arXiv:2302.08302v4, p. 10, Neumann problem (3.15) (boundary condition at r = 0), function (3.13); stated in the proof of Lemma 3.3, p. 14

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation
import Definitions.hex_0f.hex_f0.Def_BenchmarkTracking_Verification_PDE

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BenchmarkTracking.Verification

theorem phi_neumann_r {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hσB : M.sigmaB ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    ∀ h : ℝ, 0 ≤ h → pd2₁ (phiRep M ρ Pr B) (Ici 0) 0 h = 0 := by sorry

end BenchmarkTracking.Verification
