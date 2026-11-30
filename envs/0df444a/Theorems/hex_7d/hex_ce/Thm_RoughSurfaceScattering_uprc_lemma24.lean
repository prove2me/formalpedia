-- Prove2me | Theorems.hex_7d.hex_ce.Thm_RoughSurfaceScattering_uprc_lemma24
-- name    : RoughSurfaceScattering.uprc_lemma24
-- status  : Open
-- author  : @もち
-- created : 2026-11-27T15:24:28.590784+00:00
-- url     : https://prove2.me/theorems/7dcef49c-a9ad-5d0f-b09c-b37c99f8ccb9
-- title:
--   UPRC solutions are represented by their traces at every height (Lemma 2.4, (i)⇒(iv))
-- statement:
--   Let $k>0$ and $H\in\mathbb R$. Let $v\in C^2(U_H^+)$ solve $\Delta v+k^2v=0$ in $U_H^+$, be bounded on every strip $U_H^+\setminus U_a^+$, and satisfy (2.3) at some height $h_0$ with a density $\varphi\in L^\infty$. Then for every $h>H$,
--   $$v(x)=2\int_{\mathbb R}\frac{\partial\Phi_k(x,y)}{\partial y_2}\Big|_{y=(t,h)}v(t,h)\,dt\qquad(x\in U_h^+).$$
--   This is Lemma 2.4 ((i)⇒(iv)) of the paper, quoted from Chandler-Wilde and Zhang. $v$ is the uniform limit on compacts of radiating solutions that are bounded on strips; $w=v-2\int\partial_{y_2}\Phi\,v|_{\Gamma_h}$ is then a bounded UPRC solution in $U_h^+$ with $w=0$ on $\Gamma_h$, and the uniqueness of the half-plane Dirichlet problem gives $w=0$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Lemma 2.4 (from S. N. Chandler-Wilde and B. Zhang, Proc. R. Soc. Lond. A 454 (1998) 519-542).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Lemma 2.4 ((i) ⇒ (iv)) of the paper, from Chandler-Wilde and Zhang: a Helmholtz solution in
`U_H^+`, bounded on every strip `U_H^+ \ U_a^+` and satisfying the UPRC, is represented by (2.3)
at every height `h > H` with density its own trace on `Γ_h`. -/
theorem uprc_lemma24 (k : ℝ) (hk : 0 < k) (H : ℝ) (v : R2 → ℂ)
    (hv : ContDiffOn ℝ 2 v (Uplus H)) (hH : IsHelmholtzOn (Uplus H) k v)
    (hb : ∀ a : ℝ, ∃ C : ℝ, ∀ x ∈ Uplus H, x 1 ≤ a → ‖v x‖ ≤ C)
    (hrep : ∃ (h0 : ℝ) (φ : ℝ → ℂ), MemLp φ ⊤ volume ∧
      ∀ x ∈ Uplus h0, v x = 2 * ∫ t, dPhi_dy2 k x (pt t h0) * φ t) :
    ∀ h : ℝ, H < h → ∀ x ∈ Uplus h, v x = 2 * ∫ t, dPhi_dy2 k x (pt t h) * v (pt t h) := by sorry

end RoughSurfaceScattering
