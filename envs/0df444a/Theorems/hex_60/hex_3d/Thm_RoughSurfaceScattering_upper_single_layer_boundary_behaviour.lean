-- Prove2me | Theorems.hex_60.hex_3d.Thm_RoughSurfaceScattering_upper_single_layer_boundary_behaviour
-- name    : RoughSurfaceScattering.upper_single_layer_boundary_behaviour
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T08:23:34.179089+00:00
-- url     : https://prove2.me/theorems/603d6e97-246d-5c9b-af87-d2d6cfa796ac
-- title:
--   Boundary behaviour of the upper impedance single-layer potential
-- statement:
--   Let $\Gamma=\{(s,f(s))\}$ with $f\in BC^{1,1}$, $k>0$, $0<\alpha<1$, and $a<\inf f$. Let $G=G^{+(I)}_k(\cdot,\cdot;a)$ be the impedance half-plane Green's function (`Gimp k a 1`). For $\psi\in BC^{0,\alpha}(\Gamma)$, the single layer $\mathcal S\psi(x)=\int_\Gamma G(x,y)\psi(y)\,ds(y)$ satisfies:
--   1. it is continuous across $\Gamma$, i.e. $\mathcal S\psi\to\mathcal S\psi|_\Gamma$ from $D^\pm$;
--   2. $t\mapsto\mathcal S\psi(t,f(t))$ is continuous;
--   3. $\mathcal S\psi$ is differentiable in $D^+$;
--   4. $\nabla\mathcal S\psi$ has continuous boundary values from $D^+$;
--   5. $\mathcal S\psi$ and $\nabla\mathcal S\psi$ are bounded on $D^+\cap\{x_2\le h\}$ for every $h>\sup f$.
--
--   *Proof sketch.*
--   - Use the same splitting $G=\Phi_k+R$.
--   - Continuity of the single layer is Colton–Kress Thm 2.12.
--   - The one-sided boundary values of the gradient for Hölder densities are Colton–Kress Thm 2.17 and Sec. 2.4.
--   - Decay of $G$ and $\nabla_xG$ (Chandler-Wilde–Ross–Zhang) handles the unbounded tails and gives the strip bounds.
-- source:
--   D. Colton and R. Kress, Integral Equation Methods in Scattering Theory (Wiley 1983), Thms 2.12, 2.13, 2.17 and Sec. 2.4 (Hölder regularity up to the boundary); S. N. Chandler-Wilde, C. R. Ross and B. Zhang, Scattering by infinite one-dimensional rough surfaces, Proc. R. Soc. Lond. A 455 (1999), Sec. 3 (kernel decay, extension to unbounded graphs); C. Wu and J. Yang, arXiv:2406.06129v2, Sec. 4.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem upper_single_layer_boundary_behaviour (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ)
    (hk : 0 < k) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) :
    a < finf f → ∀ ψ : ℝ → ℂ, IsBC0AlphaGam f α ψ →
      (∀ s : ℝ, Tendsto (fun x => singleLayer f k a 1 ψ x)
        (𝓝[Dplus f] (gpt f s)) (𝓝 (singleLayer f k a 1 ψ (gpt f s)))) ∧
      (∀ s : ℝ, Tendsto (fun x => singleLayer f k a 1 ψ x)
        (𝓝[Dminus f] (gpt f s)) (𝓝 (singleLayer f k a 1 ψ (gpt f s)))) ∧
      Continuous (fun t => singleLayer f k a 1 ψ (gpt f t)) ∧
      (∀ x ∈ Dplus f, DifferentiableAt ℝ (fun y => singleLayer f k a 1 ψ y) x) ∧
      (∃ g : ℝ → (R2 →L[ℝ] ℂ), Continuous g ∧ ∀ s : ℝ,
        Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x)
          (𝓝[Dplus f] (gpt f s)) (𝓝 (g s))) ∧
      (∀ h : ℝ, fsup f < h → ∃ C : ℝ, ∀ x ∈ Dplus f, x 1 ≤ h →
        ‖singleLayer f k a 1 ψ x‖ ≤ C ∧
        ‖fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x‖ ≤ C) := by
  sorry

end RoughSurfaceScattering
