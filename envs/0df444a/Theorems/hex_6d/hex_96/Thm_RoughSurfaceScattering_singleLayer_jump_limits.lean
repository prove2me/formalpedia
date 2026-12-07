-- Prove2me | Theorems.hex_6d.hex_96.Thm_RoughSurfaceScattering_singleLayer_jump_limits
-- name    : RoughSurfaceScattering.singleLayer_jump_limits
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T23:42:08.936824+00:00
-- url     : https://prove2.me/theorems/6d96f2a6-163e-5397-815b-94b6879f75cb
-- title:
--   Jump relations for the impedance single-layer potential on a rough interface
-- statement:
--   Let $f\in BC^{1,1}(\mathbb R)$, $k>0$, $0<\alpha<1$, $a<\inf f$, and $\psi\in BC^{0,\alpha}(\Gamma)$. Let $\mathcal S\psi(x)=\int_\Gamma G_k^{+(I)}(x,y;a)\psi(y)\,ds(y)$. At each $x^*=(s,f(s))\in\Gamma$:
--   - $\mathcal S\psi$ has the same limit from $D^+$ and from $D^-$;
--   - the one-sided limits of $\partial_{n'(x^*)}\mathcal S\psi$ exist, and their difference (upper minus lower) is $-\psi(s)$.
--
--   *Proof sketch.* Split $G=\Phi_k+(\text{smooth})$ as for the double layer. The logarithmic singularity of $\Phi_k$ gives a continuous single layer. The normal derivative jumps by $-\psi$ because the adjoint double-layer kernel has the classical $\mp\frac12\psi$ jump on a $C^{1,\alpha}$ curve with Hölder density (Colton–Kress Thm 3.1); the far part is smooth.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4, eqs. (4.6)-(4.7) citing [42, Lemma 4.1] (S. N. Chandler-Wilde and B. Zhang / Zhang and Chandler-Wilde, integral equation methods for scattering by infinite rough surfaces, Math. Methods Appl. Sci. 2003); classical jump relations: D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thms. 3.1-3.2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem singleLayer_jump_limits (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : a < finf f)
    (ψ : ℝ → ℂ) (hψ : IsBC0AlphaGam f α ψ) (s : ℝ) :
    (∃ c : ℂ,
      Tendsto (fun x => singleLayer f k a 1 ψ x) (𝓝[Dplus f] (gpt f s)) (𝓝 c) ∧
      Tendsto (fun x => singleLayer f k a 1 ψ x) (𝓝[Dminus f] (gpt f s)) (𝓝 c)) ∧
    (∃ c d : ℂ,
      Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x (normalUp f s))
        (𝓝[Dplus f] (gpt f s)) (𝓝 c) ∧
      Tendsto (fun x => fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x (normalUp f s))
        (𝓝[Dminus f] (gpt f s)) (𝓝 d) ∧ c - d = -ψ s) := by
  sorry

end RoughSurfaceScattering
