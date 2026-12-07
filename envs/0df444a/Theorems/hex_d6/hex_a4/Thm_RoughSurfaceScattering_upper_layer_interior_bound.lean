-- Prove2me | Theorems.hex_d6.hex_a4.Thm_RoughSurfaceScattering_upper_layer_interior_bound
-- name    : RoughSurfaceScattering.upper_layer_interior_bound
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T01:55:29.591088+00:00
-- url     : https://prove2.me/theorems/d6a4dca7-7181-55ff-bb8f-2593edcefb93
-- title:
--   Boundedness of the upper layer potentials in the strip above Gamma
-- statement:
--   Under the hypotheses of the upper jump relation, let $h>\sup f$. Then $\mathcal D\varphi+\mathcal S\psi$ (kernel $G^{+(I)}_{k_+}(\cdot,\cdot;h_-)$) is bounded on $\{x\in D^+: x_2\le h\}$.
--   *Proof sketch.*
--   1. Split each potential into the integral over $|t-x_1|\ge1$ and over $|t-x_1|<1$.
--   2. The far part is bounded by $\|\varphi\|_\infty,\|\psi\|_\infty$ times $\int(1+|t|)^{-3/2}dt$, using the uniform kernel bounds for $x_2-h_-$ in a compact range.
--   3. In the near part, the single layer has an integrable log singularity. The double layer near $\Gamma$ is bounded uniformly by the standard estimate $|\mathcal D\varphi(x)|\le C\|\varphi\|_{C^{0,\alpha}}$ for $C^{1,1}$ arcs (subtract $\varphi(x^*)$ at the nearest boundary point and use Gauss' lemma; Colton–Kress Thm 3.1). This is uniform in $x_1$ because $f\in BC^{1,1}$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (jump relations of the layer potentials, used for the ansatz (4.5)); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thm. 3.1 (jump relations: single layer continuous, double layer jumps by +-phi/2, direct values continuous on Gamma); B. Zhang and S. N. Chandler-Wilde, Integral equation methods for scattering by infinite rough surfaces, Math. Methods Appl. Sci. 26 (2003), Sect. 3 (layer potentials with impedance half-plane Green's function on rough surfaces).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem upper_layer_interior_bound (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (h : ℝ) (hh : fsup f < h) :
    ∃ C : ℝ, ∀ x ∈ Dplus f, x 1 ≤ h →
      ‖doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x‖ ≤ C := by
  sorry

end RoughSurfaceScattering
