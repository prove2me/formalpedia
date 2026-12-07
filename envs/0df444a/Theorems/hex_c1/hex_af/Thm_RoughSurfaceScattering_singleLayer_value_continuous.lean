-- Prove2me | Theorems.hex_c1.hex_af.Thm_RoughSurfaceScattering_singleLayer_value_continuous
-- name    : RoughSurfaceScattering.singleLayer_value_continuous
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T01:10:54.865148+00:00
-- url     : https://prove2.me/theorems/c1af6d43-e948-5b29-98e6-a0240e854bb6
-- title:
--   Continuity of the impedance single-layer potential across the interface
-- statement:
--   Let $f\in BC^{1,1}$, $k>0$, $0<\alpha<1$, $a<\inf f$, and $\psi\in BC^{0,\alpha}(\Gamma)$. At each $x^*=(s,f(s))$, the single-layer potential $\mathcal S\psi$, built with $G_k^{+(I)}(\cdot,\cdot;a)$, has the same limit from $D^+$ and from $D^-$.
--   *Proof sketch.*
--   1. Split $G=\Phi_k+R$ with $R$ smooth near $\Gamma$.
--   2. The logarithmic singularity of $\Phi_k$ is uniformly integrable along a $C^{1,1}$ arc, so the localised single layer is continuous on $\mathbb R^2$ (Colton–Kress Thm 3.1, or dominated convergence with the bound $|\log|x-y||\le|\log|x^*-y||+C$ for $x$ approaching non-tangentially, plus a standard uniform argument).
--   3. The far part and the $R$-part are continuous.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4, eqs. (4.6)-(4.7) citing [42, Lemma 4.1]; classical jump relations: D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thm. 3.1 (double layer jump, continuity of single layer) for Hölder densities on C^{1,alpha} curves.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem singleLayer_value_continuous (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : a < finf f)
    (ψ : ℝ → ℂ) (hψ : IsBC0AlphaGam f α ψ) (s : ℝ) :
    ∃ c : ℂ,
      Tendsto (fun x => singleLayer f k a 1 ψ x) (𝓝[Dplus f] (gpt f s)) (𝓝 c) ∧
      Tendsto (fun x => singleLayer f k a 1 ψ x) (𝓝[Dminus f] (gpt f s)) (𝓝 c) := by
  sorry

end RoughSurfaceScattering
