-- Prove2me | Theorems.hex_50.hex_e7.Thm_RoughSurfaceScattering_point_source_cutoff_data_regular
-- name    : RoughSurfaceScattering.point_source_cutoff_data_regular
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T02:33:51.747324+00:00
-- url     : https://prove2.me/theorems/50e7edf3-74a5-5bb9-9a8a-47320012af31
-- title:
--   Hoelder regularity of the cut-off point-source transmission data
-- statement:
--   Let $f\in BC^{1,1}$ (with $C^{2,\lambda}$ regularity), $k_+>0$, $\mu$ as in ParamCond, and $s_0\in\mathbb R$. There is $\delta_0>0$ such that the following holds for $0<\delta<\delta_0$, every smooth compactly supported cut-off $\chi$, and every $j\ge1$. With $z_j=(s_0,f(s_0))-(\delta/j)\nu(s_0)$, the boundary function $s\mapsto(\mu^{-1}-1)\chi(s,f(s))\Phi_{k_+}((s,f(s)),z_j)$ lies in $BC^{1,1/2}(\Gamma)$.
--   *Proof sketch.*
--   1. For $\delta$ small, $z_j\notin\Gamma$. Near $s_0$ this holds because $\Gamma$ is a $C^{1,1}$ graph and $z_j$ is displaced along the normal by $\delta/j<\delta_0$ (tubular neighbourhood). The cut-off only sees a compact part of $\Gamma$.
--   2. Hence $y\mapsto\chi(y)\Phi_{k_+}(y,z_j)$ is $C^\infty$ with compact support in a neighbourhood of $\Gamma\cap\operatorname{supp}\chi$, so its composition with $s\mapsto(s,f(s))$ is bounded and $C^1$.
--   3. Its surface gradient involves $f'$, which is Lipschitz. So it is Lipschitz with compact support, hence Hölder-$1/2$ and bounded.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 5, proof of Theorem 5.3 (point source with cut-off, model singular part (mu-1)/(mu(mu+1)) Phi_0); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Sect. 2.2 (smoothness of Phi_k away from the source).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem point_source_cutoff_data_regular (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hf2 : IsC2Lambda lam f)
    (kp km μ : ℝ) (hpar : ParamCond kp km μ) (s0 : ℝ) :
    ∃ δ0 > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < δ0 →
      ∀ χ : R2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      ∀ j : ℕ, 1 ≤ j →
        IsBC1AlphaGam f (1 / 2) (fun s => ((μ⁻¹ - 1 : ℝ) : ℂ) * (χ (gpt f s) : ℂ) *
          Phi kp (gpt f s) (gpt f s0 - (δ / (j : ℝ)) • normal f s0)) := by
  sorry

end RoughSurfaceScattering
