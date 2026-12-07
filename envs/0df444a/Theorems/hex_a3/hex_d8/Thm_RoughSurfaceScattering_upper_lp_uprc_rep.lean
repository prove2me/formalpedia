-- Prove2me | Theorems.hex_a3.hex_d8.Thm_RoughSurfaceScattering_upper_lp_uprc_rep
-- name    : RoughSurfaceScattering.upper_lp_uprc_rep
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T16:35:14.386062+00:00
-- url     : https://prove2.me/theorems/a3d81e25-d056-5699-9f9b-f5481097df22
-- title:
--   Upward radiation representation of the upper layer potential
-- statement:
--   Let $f\in BC^{1,1}$, $k_+>0$, $0<\alpha<1$, $h_-<\inf f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$, and let $u=\mathcal D^+\varphi+\mathcal S^+\psi$ be built on $G_{k_+}^{+(I)}(\cdot,\cdot;h_-)$. Then there are $h$ and $\chi\in L^\infty(\mathbb R)$ with $U_h^+\subseteq D^+$ and $u(x)=2\int_{\Gamma_h}\partial_{y_2}\Phi_{k_+}(x,y)\,\chi(y)\,ds(y)$ for $x\in U_h^+$, i.e. the representation (2.3) of Definition 2.2.
--   *Proof ([42, Lemma 4.3]).* Take $h>\sup f$ and $\chi=u|_{\Gamma_h}$, which is bounded. $u$ is a bounded Helmholtz solution in $U_h^+$ that satisfies the UPRC, because $G^{+(I)}$ does (Section 2), and the representation follows.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (layer potentials (4.1) with kernel G^{+(I)}_{k_+}(., .; h_-), the ansatz (4.2) and the properties used in the proof of Theorem 4.2), citing [42] (Zhang & Chandler-Wilde, Lemmas 4.1-4.4).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Section 4 ([42, Lemma 4.3]): above `Γ` the upper layer potential has the UPRC representation (2.3). -/
theorem upper_lp_uprc_rep (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) :
    ∃ (h : ℝ) (χ : ℝ → ℂ), MemLp χ ⊤ volume ∧ Uplus h ⊆ Dplus f ∧
      ∀ x ∈ Uplus h, doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x =
        2 * ∫ t, dPhi_dy2 kp x (pt t h) * χ t := by
  sorry

end RoughSurfaceScattering
