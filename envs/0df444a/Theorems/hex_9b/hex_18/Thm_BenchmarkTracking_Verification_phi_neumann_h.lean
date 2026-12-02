-- Prove2me | Theorems.hex_9b.hex_18.Thm_BenchmarkTracking_Verification_phi_neumann_h
-- name    : BenchmarkTracking.Verification.phi_neumann_h
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:49:43.869162+00:00
-- url     : https://prove2.me/theorems/9b18a448-2236-588a-b84c-ba6c5d1b1d2f
-- title:
--   Neumann condition $\varphi_h(r,0)=\beta e^{-r}$
-- statement:
--   **Neumann condition of $\varphi$ in $h$**: the boundary condition $\varphi_h(r,0)=\beta e^{-r}$ of the Neumann problem (3.15).
--
--   Assume the standing assumptions of the model, $\rho>0$ and $\sigma_B\neq0$, and let $B=(B^0,B^1,B^2)$ be a standard three-dimensional Brownian motion. For $(r,h)\in\mathbb R_+^2$ let
--
--   $$
--   \varphi(r,h)=-\beta\,\mathbb E\Big[\int_0^\infty e^{-\rho s-R^r_s}\,dG^h_s\Big]
--   $$
--
--   be the function (3.13). Here $R^r$ is the reflected drifted Brownian motion (3.2) started at $r$, and $G^h_s=0\vee\{\max_{l\le s}(\mu_B l+\sigma_B B^0_l)-h\}$ is the regulator of the reflected process (3.14) started at $h$. Then for every $r\ge0$ the one-sided partial derivative of $\varphi$ in $h$ at $h=0$ exists and
--
--   $$
--   \varphi_h(r,0)=\beta e^{-r}.
--   $$
--
--   This is one of the two boundary conditions of the Neumann problem (3.15). The paper states it at the start of the proof of Lemma 3.3, as a consequence of Lemma 3.4. Together with the interior equation and the condition $\varphi_r(0,h)=0$, it makes $\varphi$ a classical solution of (3.15).
--
--   **Formalization Note** The partial derivative is `pd2₂ φ (Ici 0) r 0`, the derivative of $h\mapsto\varphi(r,h)$ within $[0,\infty)$ at $0$, so it is one-sided.
-- source:
--   Bo, Huang & Yu, Stochastic control problems with state-reflections arising from relaxed benchmark tracking, arXiv:2302.08302v4, p. 10, Neumann problem (3.15) (boundary condition at h = 0), function (3.13); stated in the proof of Lemma 3.3, p. 14

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation
import Definitions.hex_0f.hex_f0.Def_BenchmarkTracking_Verification_PDE

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BenchmarkTracking.Verification

theorem phi_neumann_h {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hσB : M.sigmaB ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    ∀ r : ℝ, 0 ≤ r → pd2₂ (phiRep M ρ Pr B) (Ici 0) r 0 = M.beta * Real.exp (-r) := by sorry

end BenchmarkTracking.Verification
