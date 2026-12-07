-- Prove2me | Theorems.hex_6d.hex_3d.Thm_RoughSurfaceScattering_Gimp_source_uprc
-- name    : RoughSurfaceScattering.Gimp_source_uprc
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T04:33:40.976489+00:00
-- url     : https://prove2.me/theorems/6d3d0be2-30bb-5fa1-a06a-eae8c97bfef0
-- title:
--   The impedance Green's function and its source derivatives are bounded upward-radiating solutions above the source
-- statement:
--   Let $k>0$ and $a\in\mathbb R$, and let $G(x,y)=G_k^{+(I)}(x,y;a)$ be the impedance Green's function of $\{x_2>a\}$. Fix $y$ with $y_2>a$, and fix $H>y_2$. Then:
--   - $G(\cdot,y)$ is bounded on $U_H^+\cap\{x_2\le b\}$ for every $b$, and lies in $\mathrm{UPRC}(U_H^+,k)$ in the sense of Definition 2.2. That is, it solves the Helmholtz equation in $U_H^+$, and for some $h_0\ge H$ and some $\phi\in L^\infty(\mathbb R)$,
--   $$G(x,y)=2\int\partial_{y_2}\Phi_k(x,(t,h_0))\,\phi(t)\,dt\qquad(x_2>h_0).$$
--   - For every direction $v$, the function $x\mapsto\nabla_yG(x,y)\cdot v$ is $C^2$ on $U_H^+$, bounded on every strip $U_H^+\cap\{x_2\le b\}$, and lies in $\mathrm{UPRC}(U_H^+,k)$.
--
--   This is the radiation property of the impedance Green's function. Combined with the representation lemma for upward-radiating solutions (`uprc_lemma24`), it gives the half-plane representation of $G(\cdot,y)$ at every height above the source.
--
--   *Proof sketch.*
--   1. Use the Fourier representation of $G-\Phi_k(\cdot,y)$ (Chandler-Wilde 1997, eq. (2.3)): for $x_2>y_2$, $G(x,y)$ is a superposition of upward-propagating and evanescent waves $e^{i(\xi x_1+\sqrt{k^2-\xi^2}x_2)}$. The same holds for $\Phi_k$ in $x_2>y_2$, by the Weyl/Sommerfeld representation.
--   2. Hence $G(\cdot,y)$ is given by the angular-spectrum representation above any $h_0>y_2$. This is equivalent to the half-plane Dirichlet representation with $\phi=G(\cdot,y)|_{x_2=h_0}$, which is bounded by the decay $|G|\lesssim(1+|x_1-y_1|)^{-3/2}$ (Lemma 2.2).
--   3. The source derivatives are handled by differentiating the spectral representation in $y$. This is legitimate for $x_2>H>y_2$, thanks to the exponential decay of the evanescent part.
-- source:
--   S. N. Chandler-Wilde, Impedance problem for scattering by an infinite rough surface, Math. Methods Appl. Sci. 20 (1997), Thm. 2.1 and Lemma 2.2 (G(.,y) satisfies the UPRC; decay bounds); C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Definition 2.2 (UPRC) and Sect. 2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem Gimp_source_uprc (k : ℝ) (hk : 0 < k) (a : ℝ) (y : R2) (hay : a < y 1)
    (H : ℝ) (hyH : y 1 < H) :
    ((∀ b : ℝ, ∃ C : ℝ, ∀ x ∈ Uplus H, x 1 ≤ b → ‖Gimp k a 1 x y‖ ≤ C) ∧
      IsUPRC (Uplus H) k (fun x => Gimp k a 1 x y)) ∧
    ∀ v : R2,
      ContDiffOn ℝ 2 (fun x => fderiv ℝ (fun y' => Gimp k a 1 x y') y v) (Uplus H) ∧
      (∀ b : ℝ, ∃ C : ℝ, ∀ x ∈ Uplus H, x 1 ≤ b →
        ‖fderiv ℝ (fun y' => Gimp k a 1 x y') y v‖ ≤ C) ∧
      IsUPRC (Uplus H) k (fun x => fderiv ℝ (fun y' => Gimp k a 1 x y') y v) := by
  sorry

end RoughSurfaceScattering
