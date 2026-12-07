-- Prove2me | Theorems.hex_d9.hex_bc.Thm_RoughSurfaceScattering_doubleLayer_value_jump
-- name    : RoughSurfaceScattering.doubleLayer_value_jump
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T01:10:56.242534+00:00
-- url     : https://prove2.me/theorems/d9bc282f-0b1f-55ac-b1cf-b96813ec4b7b
-- title:
--   Value jump of the impedance double-layer potential across the interface
-- statement:
--   Let $f\in BC^{1,1}$, $k>0$, $0<\alpha<1$, $a<\inf f$, and $\varphi\in BC^{1,\alpha}(\Gamma)$. At each $x^*=(s,f(s))$, the one-sided limits of $\mathcal D\varphi$, built with $G_k^{+(I)}(\cdot,\cdot;a)$ and $n'$ pointing into $D^+$, exist from $D^+$ and from $D^-$, and their difference (upper minus lower) is $\varphi(s)$.
--   *Proof sketch.*
--   1. Write $G=\Phi_k+R$ with $R$ smooth near $\Gamma$ (the image line lies below $\Gamma$).
--   2. Localise with a cutoff near $x^*$; the far part and the $R$-part are continuous across $\Gamma$.
--   3. The local $\Phi_k$ double layer with Hölder density on a $C^{1,1}$ arc satisfies $\mathcal D\varphi_\pm=K\varphi\pm\frac12\varphi$ on the side the normal points to / away from (Colton–Kress Thm 3.1). This gives the jump $\varphi(s)$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4, eqs. (4.6)-(4.7) citing [42, Lemma 4.1]; classical jump relations: D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thm. 3.1 (double layer jump, continuity of single layer) for Hölder densities on C^{1,alpha} curves.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem doubleLayer_value_jump (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : a < finf f)
    (φ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (s : ℝ) :
    ∃ c d : ℂ,
      Tendsto (fun x => doubleLayer f k a 1 φ x) (𝓝[Dplus f] (gpt f s)) (𝓝 c) ∧
      Tendsto (fun x => doubleLayer f k a 1 φ x) (𝓝[Dminus f] (gpt f s)) (𝓝 d) ∧ c - d = φ s := by
  sorry

end RoughSurfaceScattering
