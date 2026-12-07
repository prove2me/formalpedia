-- Prove2me | Theorems.hex_81.hex_a1.Thm_RoughSurfaceScattering_lower_ansatz_boundary_limit
-- name    : RoughSurfaceScattering.lower_ansatz_boundary_limit
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T01:26:01.163947+00:00
-- url     : https://prove2.me/theorems/81a17b69-3f58-5035-8a6a-fa7d865c9c0e
-- title:
--   Boundary limits and boundedness of the lower ansatz on the strip
-- statement:
--   Let $f\in BC^{1,1}$, $k_->0$, $\mu>0$, $h_+>\sup f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$, and $h<\inf f$. Let $u$ be the lower ansatz on $S=\overline{D^-}\setminus U_h^-$: $u=\mu^{-1}(\mathcal D\varphi+\mathcal S\psi)$ in $D^-$ and $u=\mu^{-1}(\mathcal D\varphi+\mathcal S\psi-\frac12\varphi)$ on $\Gamma$, with $G_{k_-}^{-(I)}(\cdot,\cdot;h_+)$. Then:
--   - for every $s$, $u(x)\to u(s,f(s))$ as $x\to(s,f(s))$ within $S$;
--   - $u$ is bounded on $S$.
--   *Proof sketch.* As in the upper case, using the jump relation $\mathcal D\varphi\to\mathcal D\varphi(x^*)-\frac12\varphi$ from $D^-$, continuity of $\mathcal S\psi$, uniformity along $\Gamma$, and kernel decay.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (jump relations (4.19)-(4.20), [42, Lemma 4.1]); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thm. 3.1 (limits of layer potentials on the boundary, uniformly along Gamma).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem lower_ansatz_boundary_limit (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (km μ : ℝ) (hkm : 0 < km)
    (hμ : 0 < μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp : ℝ) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (h : ℝ) (hh : h < finf f) :
    (∀ s : ℝ, Tendsto (fun x => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x +
        singleLayer f km hp (-1) ψ x + (if x 1 < f (x 0) then 0 else -(φ (x 0) / 2))))
        (𝓝[stripMinus f h] (gpt f s))
        (𝓝 ((μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ (gpt f s) +
          singleLayer f km hp (-1) ψ (gpt f s) + -(φ s / 2))))) ∧
      ∃ C : ℝ, ∀ x ∈ stripMinus f h, ‖(μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x +
        singleLayer f km hp (-1) ψ x + (if x 1 < f (x 0) then 0 else -(φ (x 0) / 2)))‖ ≤ C := by
  sorry

end RoughSurfaceScattering
