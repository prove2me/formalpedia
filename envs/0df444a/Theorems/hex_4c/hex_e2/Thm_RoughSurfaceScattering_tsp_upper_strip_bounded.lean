-- Prove2me | Theorems.hex_4c.hex_e2.Thm_RoughSurfaceScattering_tsp_upper_strip_bounded
-- name    : RoughSurfaceScattering.tsp_upper_strip_bounded
-- status  : Proved
-- author  : @もち
-- created : 2026-11-27T15:24:34.993976+00:00
-- url     : https://prove2.me/theorems/4ce2376a-78e0-40d9-aa65-89bc7aea7b36
-- title:
--   The upper TSP field is bounded on horizontal strips
-- statement:
--   Let $(u_+,u_-)$ solve the TSP and let $H>f^+$. Then for every $a$, $u_+$ is bounded on $\{x:H<x_2\le a\}$.
--   *Proof idea.* On $\{f\le x_2\le h_+\}$ this is the $BC^1$ condition. For $x_2>h_0+1$ it follows from the UPRC representation, since $\int|\partial_{y_2}\Phi_k(x,(t,h_0))|\,dt$ is bounded for $x_2-h_0\ge1$. In between, the growth condition $|x_2|^\beta|u_+|\le C$ bounds $u_+$ away from $x_2=0$. Near the line $x_2=0$, interior estimates for the Helmholtz equation on unit balls, which bound $|u(x)|$ by the sup of $|u|$ on a ball around $x$, give a uniform bound.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Lemma 2.4 (from S. N. Chandler-Wilde and B. Zhang, Proc. R. Soc. Lond. A 454 (1998) 519-542).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- The upper field of a TSP solution is bounded on every horizontal strip above `Γ`. -/
theorem tsp_upper_strip_bounded (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (g1 g2 : ℝ → ℂ) (up um : R2 → ℂ)
    (hu : IsTSPSolution f kp km μ g1 g2 up um) (H : ℝ) (hH : fsup f < H) :
    ∀ a : ℝ, ∃ C : ℝ, ∀ x ∈ Uplus H, x 1 ≤ a → ‖up x‖ ≤ C := by sorry

end RoughSurfaceScattering
