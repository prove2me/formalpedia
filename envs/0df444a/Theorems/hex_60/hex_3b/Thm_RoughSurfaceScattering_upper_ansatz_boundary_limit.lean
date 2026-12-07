-- Prove2me | Theorems.hex_60.hex_3b.Thm_RoughSurfaceScattering_upper_ansatz_boundary_limit
-- name    : RoughSurfaceScattering.upper_ansatz_boundary_limit
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T01:26:00.378282+00:00
-- url     : https://prove2.me/theorems/603b25bf-9b10-5afe-ad0d-ce6d4b00b232
-- title:
--   Boundary limits and boundedness of the upper ansatz on the strip
-- statement:
--   Let $f\in BC^{1,1}$, $k_+>0$, $h_-<\inf f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$, and $h>\sup f$. Let $u$ be the upper ansatz on $S=\overline{D^+}\setminus U_h^+$: $u=\mathcal D\varphi+\mathcal S\psi$ in $D^+$ and $u=\mathcal D\varphi+\mathcal S\psi+\frac12\varphi$ on $\Gamma$. Then:
--   - for every $s$, $u(x)\to u(s,f(s))$ as $x\to(s,f(s))$ within $S$;
--   - $u$ is bounded on $S$.
--   *Proof sketch.*
--   1. Approaching within $D^+$, the jump relation gives $\mathcal D\varphi\to\mathcal D\varphi(x^*)+\frac12\varphi(s)$ (direct value plus half the density), while $\mathcal S\psi$ is continuous. Approaching along $\Gamma$, the direct values are continuous in $s$ for Hölder densities. Together these give the limit.
--   2. Boundedness: the jump estimates hold uniformly along $\Gamma$ because $f\in BC^{1,1}$ and the densities are uniformly Hölder. Away from $\Gamma$, the kernel decay $(1+|x_1-y_1|)^{-3/2}$ gives a uniform bound.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (jump relations (4.19)-(4.20), [42, Lemma 4.1]); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thm. 3.1 (limits of layer potentials on the boundary, uniformly along Gamma).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem upper_ansatz_boundary_limit (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (h : ℝ) (hh : fsup f < h) :
    (∀ s : ℝ, Tendsto (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x +
        (if f (x 0) < x 1 then 0 else φ (x 0) / 2)) (𝓝[stripPlus f h] (gpt f s))
        (𝓝 (doubleLayer f kp hm 1 φ (gpt f s) + singleLayer f kp hm 1 ψ (gpt f s) + φ s / 2))) ∧
      ∃ C : ℝ, ∀ x ∈ stripPlus f h, ‖doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x +
        (if f (x 0) < x 1 then 0 else φ (x 0) / 2)‖ ≤ C := by
  sorry

end RoughSurfaceScattering
