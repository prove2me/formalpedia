-- Prove2me | Theorems.hex_68.hex_26.Thm_RoughSurfaceScattering_upper_layer_potential_regularity
-- name    : RoughSurfaceScattering.upper_layer_potential_regularity
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T03:20:12.501706+00:00
-- url     : https://prove2.me/theorems/68260329-9fa0-55f9-9e8d-c254ea32748d
-- title:
--   Regularity of the upper impedance layer potentials up to the rough boundary (jump relations, C1 traces, strip bounds)
-- statement:
--   Let $f\in BC^{1,1}$, $k>0$, $0<\alpha<1$, $a<\inf f$, and use the layer potentials $\mathcal D,\mathcal S$ with kernel $G^{+(I)}_k(\cdot,\cdot;a)$ and normal $n'$ into $D^+$. This is the content of [42, Lemma 4.1] and the jump relations (4.19)–(4.20), in one statement.
--
--   **(i)** For all $\varphi\in BC^{1,\alpha}(\Gamma)$ and $\psi\in BC^{0,\alpha}(\Gamma)$, with $u=\mathcal D\varphi+\mathcal S\psi$:
--   - (a) $u(x)\to u(s,f(s))\pm\varphi(s)/2$ as $x\to(s,f(s))$ from $D^\pm$.
--   - (b) The direct values $t\mapsto u(t,f(t))$ are continuous.
--   - (c) $\nabla u$ extends continuously from $D^+$ to $\Gamma$ (a continuous trace $g$).
--   - (d) For every $h>\sup f$, $u$ and $\nabla u$ are bounded on $D^+\cap\{x_2\le h\}$.
--
--   **(ii)** For each bounded open $D_0\subseteq D^+$ there is $C$ with $|\mathcal D\varphi|+|\nabla\mathcal D\varphi|\le C\|\varphi\|_{1,\alpha}$ and $|\mathcal S\psi|+|\nabla\mathcal S\psi|\le C\|\psi\|_{0,\alpha}$ on $D_0$.
--
--   *Proof sketch.*
--   1. Decompose $G^{+(I)}_k=\Phi_k+R$, where $R$ is smooth near $\Gamma$ (since $a<\inf f$) and $R$ and its derivatives decay like $(1+|x_1-y_1|)^{-3/2}$ uniformly for $x_2$ in compacts.
--   2. The $R$-part and the far part of the $\Phi_k$-part are $C^1$ up to $\Gamma$, and uniformly bounded, by dominated convergence.
--   3. The local $\Phi_k$-part on arcs of a $C^{1,1}$ curve satisfies the classical jump relations and $C^{1,\alpha}$ estimates up to the boundary (Colton–Kress Thms 3.1–3.3, using Maue's identity for the double-layer gradient). These are uniform along $\Gamma$ because $f\in BC^{1,1}$, and they are linear in the density norms. This gives (a)–(d) and (ii).
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 ([42, Lemma 4.1]: mapping properties of the layer potentials with densities in BC^{1,alpha}(Gamma) x BC^{0,alpha}(Gamma); jump relations (4.19)-(4.20)); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thms. 3.1-3.3 (jump relations and C^{1,alpha} regularity of layer potentials up to the boundary); B. Zhang and S. N. Chandler-Wilde, Integral equation methods for scattering by infinite rough surfaces, Math. Methods Appl. Sci. 26 (2003), Sect. 3 (layer potentials with the impedance half-plane Green's function on rough surfaces, uniform estimates).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem upper_layer_potential_regularity (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : a < finf f) :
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
        ‖fderiv ℝ (fun y => doubleLayer f k a 1 φ y + singleLayer f k a 1 ψ y) x‖ ≤ C)) ∧
    (∀ D0 : Set R2, IsOpen D0 → Bornology.IsBounded D0 → D0 ⊆ Dplus f →
      ∃ C : ℝ,
        (∀ φ : ℝ → ℂ, IsBC1AlphaGam f α φ → ∀ x ∈ D0,
          ‖doubleLayer f k a 1 φ x‖ ≤ C * holderNorm1 f α φ ∧
          ‖fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x‖ ≤ C * holderNorm1 f α φ) ∧
        (∀ ψ : ℝ → ℂ, IsBC0AlphaGam f α ψ → ∀ x ∈ D0,
          ‖singleLayer f k a 1 ψ x‖ ≤ C * holderNorm0 f α ψ ∧
          ‖fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x‖ ≤ C * holderNorm0 f α ψ)) := by
  sorry

end RoughSurfaceScattering
