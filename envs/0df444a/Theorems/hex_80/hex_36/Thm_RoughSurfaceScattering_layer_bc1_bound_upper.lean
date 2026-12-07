-- Prove2me | Theorems.hex_80.hex_36.Thm_RoughSurfaceScattering_layer_bc1_bound_upper
-- name    : RoughSurfaceScattering.layer_bc1_bound_upper
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T03:06:25.568169+00:00
-- url     : https://prove2.me/theorems/80361fa1-ffcb-53fd-9b9b-bfa8e4870f67
-- title:
--   Uniform C1 bounds for the upper layer potentials on bounded subsets of D+
-- statement:
--   Let $f\in BC^{1,1}$, $k>0$, $0<\alpha<1$, $a<\inf f$, and let $D_0\subseteq D^+$ be open and bounded. Use the kernel $G^{+(I)}_k(\cdot,\cdot;a)$. There is $C$ such that for all $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$ and $x\in D_0$:
--   $$|\mathcal D\varphi(x)|+|\nabla\mathcal D\varphi(x)|\le C\|\varphi\|_{1,\alpha,\Gamma},\qquad |\mathcal S\psi(x)|+|\nabla\mathcal S\psi(x)|\le C\|\psi\|_{0,\alpha,\Gamma}.$$
--   *Proof sketch.*
--   1. Split the integrals into $|t-x_1|>R$ and $|t-x_1|\le R$. The far part is bounded by the sup norms, using kernel decay $(1+|x_1-t|)^{-3/2}$ for the kernel and its first derivatives, uniformly for $x$ in the bounded set $D_0$.
--   2. The near part on the compact arc obeys the classical $C^{1,\alpha}$ estimates up to the boundary for single and double layer potentials on $C^{1,1}$ arcs (Colton–Kress Thms 3.1–3.3). These are linear in the Hölder norms of the densities. The double-layer gradient uses Maue's identity, which involves the surface gradient of $\varphi$.
--
--   Combined with the reflection $x_2\mapsto-x_2$, this also gives the $\sigma=-1$ statements `doubleLayer_bc1_bound_lower` and `singleLayer_bc1_bound_lower`.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 ([42, Lemma 4.1]: layer potentials with densities in BC^{1,alpha} x BC^{0,alpha} are BC^1 up to Gamma, with norm bounds); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thms. 3.1-3.3 (Hoelder estimates for layer potentials on C^{1,1} boundaries).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem layer_bc1_bound_upper (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : a < finf f)
    (D0 : Set R2) (hD0 : IsOpen D0) (hb : Bornology.IsBounded D0) (hsub : D0 ⊆ Dplus f) :
    ∃ C : ℝ,
      (∀ φ : ℝ → ℂ, IsBC1AlphaGam f α φ → ∀ x ∈ D0,
        ‖doubleLayer f k a 1 φ x‖ ≤ C * holderNorm1 f α φ ∧
        ‖fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x‖ ≤ C * holderNorm1 f α φ) ∧
      (∀ ψ : ℝ → ℂ, IsBC0AlphaGam f α ψ → ∀ x ∈ D0,
        ‖singleLayer f k a 1 ψ x‖ ≤ C * holderNorm0 f α ψ ∧
        ‖fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x‖ ≤ C * holderNorm0 f α ψ) := by
  sorry

end RoughSurfaceScattering
