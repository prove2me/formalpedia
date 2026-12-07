-- Prove2me | Theorems.hex_61.hex_b5.Thm_RoughSurfaceScattering_upper_ansatz_strip_value
-- name    : RoughSurfaceScattering.upper_ansatz_strip_value
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T00:23:52.111729+00:00
-- url     : https://prove2.me/theorems/61b57b8c-a1e7-560b-8253-bc302b60cb1e
-- title:
--   Continuity and boundedness of the upper ansatz on the closed strip
-- statement:
--   Let $f\in BC^{1,1}$, $k_+>0$, $h_-<\inf f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$, and $h>\sup f$. Set $u=\mathcal D\varphi+\mathcal S\psi$ in $D^+$, and $u=\mathcal D\varphi+\mathcal S\psi+\frac12\varphi$ on $\Gamma$, where on $\Gamma$ the layers are given by their direct values. Then $u$ is continuous and bounded on the closed strip $\overline{D^+}\setminus U_h^+$.
--   *Proof sketch.*
--   1. By the jump relation $\lim_{D^+}\mathcal D\varphi=\mathcal D\varphi|_\Gamma+\frac12\varphi$ and the continuity of $\mathcal S\psi$, $u$ is continuous up to $\Gamma$.
--   2. Boundedness follows from the uniform kernel bounds $|G|,|\nabla G|\le C(1+|x_1-y_1|)^{-3/2}$ for $x_2\le h$ (impedance Green's function decay), together with the uniform local estimates of the layer potentials near $\Gamma$ (Colton–Kress, Thm 3.1, applied uniformly along $\Gamma$ since $f\in BC^{1,1}$).
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (the ansatz u_+ = (D+S) in D^+ belongs to BC^1 of the strip, by [42, Lemma 4.1] / [DTS03]); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thms. 3.1-3.3 (layer potentials with Hölder densities are C^1 up to the boundary).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem upper_ansatz_strip_value (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (h : ℝ) (hh : fsup f < h) :
    ContinuousOn (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x +
        (if f (x 0) < x 1 then 0 else φ (x 0) / 2)) (stripPlus f h) ∧
      ∃ C : ℝ, ∀ x ∈ stripPlus f h, ‖doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x +
        (if f (x 0) < x 1 then 0 else φ (x 0) / 2)‖ ≤ C := by
  sorry

end RoughSurfaceScattering
