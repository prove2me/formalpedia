-- Prove2me | Theorems.hex_b4.hex_6c.Thm_RoughSurfaceScattering_upper_double_layer_normal_continuity
-- name    : RoughSurfaceScattering.upper_double_layer_normal_continuity
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T08:09:22.366834+00:00
-- url     : https://prove2.me/theorems/b46c64d0-ab45-5bf9-8975-55caa3eeaa1b
-- title:
--   Continuity of the normal derivative of the upper double-layer potential across the boundary
-- statement:
--   Throughout, $\Gamma=\{(s,f(s))\}$ with $f\in BC^{1,1}$, $k>0$, $0<\alpha<1$, and $a<f$. $\mathcal D\varphi$ and $\mathcal S\psi$ are the double- and single-layer potentials on $\Gamma$ with kernel $G=G^{+(I)}_k(\cdot,\cdot;a)$ (`doubleLayer`/`singleLayer` with $\sigma=1$), $\varphi\in BC^{1,\alpha}(\Gamma)$, and $\psi\in BC^{0,\alpha}(\Gamma)$. For every $s$, the normal derivative $\partial_{n(s)}\mathcal D\varphi$ has the same limit at $(s,f(s))$ from $D^+$ and from $D^-$.
--
--   This is the Lyapunov–Tauber theorem (Colton–Kress, Thm 2.21), and the third block of `upper_layer_potential_jump_regularity`.
--
--   *Proof sketch.*
--   1. Write $\partial_n\mathcal D\varphi=\partial_n\mathcal D_0\varphi+(\text{smooth})$, where $\mathcal D_0$ has kernel $\Phi_k$.
--   2. For $\varphi\in C^{1,\alpha}$, Maue's identity expresses $\partial_n\mathcal D_0\varphi$ through single-layer potentials of the surface gradient of $\varphi$, plus a $k^2$ single-layer term. These have continuous normal derivatives up to the jump $\pm\psi/2$, and the two jumps cancel.
--   3. The tails are controlled by decay of the kernel.
-- source:
--   S. N. Chandler-Wilde, C. R. Ross and B. Zhang, Scattering by infinite one-dimensional rough surfaces, Proc. R. Soc. Lond. A 455 (1999), Sec. 3 (layer potentials with the impedance half-plane Green's function, Thms 3.1-3.4); D. Colton and R. Kress, Integral Equation Methods in Scattering Theory, Thms 2.12, 2.13, 2.19, 2.21, 2.23; C. Wu and J. Yang, arXiv:2406.06129v2, Sec. 4.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem upper_double_layer_normal_continuity (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) :
    (∀ φ : ℝ → ℂ, IsBC1AlphaGam f α φ → ∀ s : ℝ, ∃ c : ℂ,
      Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x (normal f s))
        (𝓝[Dplus f] (gpt f s)) (𝓝 c) ∧
      Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x (normal f s))
        (𝓝[Dminus f] (gpt f s)) (𝓝 c)) := by
  sorry

end RoughSurfaceScattering
