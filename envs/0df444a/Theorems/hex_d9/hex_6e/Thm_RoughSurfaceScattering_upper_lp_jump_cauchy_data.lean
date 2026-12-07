-- Prove2me | Theorems.hex_d9.hex_6e.Thm_RoughSurfaceScattering_upper_lp_jump_cauchy_data
-- name    : RoughSurfaceScattering.upper_lp_jump_cauchy_data
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T08:09:17.694864+00:00
-- url     : https://prove2.me/theorems/d96e627a-74ac-5bf5-985b-6ccf8e9c5e9d
-- title:
--   Jump relations, boundary continuity and strip bounds for the upper combined layer potential
-- statement:
--   Throughout, $\Gamma=\{(s,f(s))\}$ with $f\in BC^{1,1}$, $k>0$, $0<\alpha<1$, and $a<f$. $\mathcal D\varphi$ and $\mathcal S\psi$ are the double- and single-layer potentials on $\Gamma$ with kernel $G=G^{+(I)}_k(\cdot,\cdot;a)$ (`doubleLayer`/`singleLayer` with $\sigma=1$), $\varphi\in BC^{1,\alpha}(\Gamma)$, and $\psi\in BC^{0,\alpha}(\Gamma)$. Assume $a<\inf f$ and let $u=\mathcal D\varphi+\mathcal S\psi$. Then:
--   1. $u\to u|_\Gamma\pm\varphi/2$ from $D^\pm$;
--   2. $u|_\Gamma$ is continuous;
--   3. $\nabla u$ has continuous boundary values from $D^+$;
--   4. $u$ and $\nabla u$ are bounded on $D^+\cap\{x_2\le h\}$ for every $h>\sup f$.
--
--   This is the first block of `upper_layer_potential_jump_regularity`.
--
--   *Proof sketch.*
--   - $G=\Phi_k+$ a kernel that is smooth near $\Gamma$, because $a<\inf f$.
--   - The jump relations and Hölder boundary regularity follow from the classical ones for $\Phi_k$ (Colton–Kress 2.12, 2.13, 2.17), localised with a partition of unity.
--   - The tails are controlled by the $O(|x_1-y_1|^{-3/2})$ decay of $G$ and $\nabla G$ (Chandler-Wilde–Ross–Zhang Thm 3.1).
-- source:
--   S. N. Chandler-Wilde, C. R. Ross and B. Zhang, Scattering by infinite one-dimensional rough surfaces, Proc. R. Soc. Lond. A 455 (1999), Sec. 3 (layer potentials with the impedance half-plane Green's function, Thms 3.1-3.4); D. Colton and R. Kress, Integral Equation Methods in Scattering Theory, Thms 2.12, 2.13, 2.19, 2.21, 2.23; C. Wu and J. Yang, arXiv:2406.06129v2, Sec. 4.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem upper_lp_jump_cauchy_data (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) :
    (a < finf f →
    (∀ φ ψ : ℝ → ℂ, IsBC1AlphaGam f α φ → IsBC0AlphaGam f α ψ →
      (∀ s : ℝ, Tendsto (fun x => doubleLayer f k a 1 φ x + singleLayer f k a 1 ψ x)
        (𝓝[Dplus f] (gpt f s))
        (𝓝 (doubleLayer f k a 1 φ (gpt f s) + singleLayer f k a 1 ψ (gpt f s) + φ s / 2))) ∧
      (∀ s : ℝ, Tendsto (fun x => doubleLayer f k a 1 φ x + singleLayer f k a 1 ψ x)
        (𝓝[Dminus f] (gpt f s))
        (𝓝 (doubleLayer f k a 1 φ (gpt f s) + singleLayer f k a 1 ψ (gpt f s) - φ s / 2))) ∧
      Continuous (fun t => doubleLayer f k a 1 φ (gpt f t) + singleLayer f k a 1 ψ (gpt f t)) ∧
      (∃ g : ℝ → (R2 →L[ℝ] ℂ), Continuous g ∧ ∀ s : ℝ,
        Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a 1 φ y + singleLayer f k a 1 ψ y) x)
          (𝓝[Dplus f] (gpt f s)) (𝓝 (g s))) ∧
      (∀ h : ℝ, fsup f < h → ∃ C : ℝ, ∀ x ∈ Dplus f, x 1 ≤ h →
        ‖doubleLayer f k a 1 φ x + singleLayer f k a 1 ψ x‖ ≤ C ∧
        ‖fderiv ℝ (fun y => doubleLayer f k a 1 φ y + singleLayer f k a 1 ψ y) x‖ ≤ C))) := by
  sorry

end RoughSurfaceScattering
