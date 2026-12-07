-- Prove2me | Theorems.hex_cb.hex_05.Thm_RoughSurfaceScattering_upper_ansatz_strip_bc1
-- name    : RoughSurfaceScattering.upper_ansatz_strip_bc1
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T16:35:14.607294+00:00
-- url     : https://prove2.me/theorems/cb054244-dc47-5f01-9330-fc0f66d82245
-- title:
--   BC^1 regularity of the upper ansatz on a strip above the interface
-- statement:
--   Let $f\in BC^{1,1}$, $k_+>0$, $0<\alpha<1$, $h_-<\inf f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$, and let $u=\mathcal D^+\varphi+\mathcal S^+\psi$ be built on $G_{k_+}^{+(I)}(\cdot,\cdot;h_-)$. Let $w=u$ in $D^+$ and $w=u+\varphi/2$ on $\Gamma$, the boundary value from the jump relation. Then there are $h>\sup f$ and a map $Dw$ such that $w$ is $BC^1$ (bounded, with bounded continuous derivative $Dw$) on the closed strip $\overline{D^+}\setminus U_h^+$.
--   *Proof ([42, Lemmas 4.1, 4.4]).* For $\varphi\in BC^{1,\alpha}$ and $\psi\in BC^{0,\alpha}$, $\mathcal D\varphi$ and $\mathcal S\psi$ extend from $D^+$ to $\overline{D^+}$ as $C^{1}$ functions with Hölder-continuous, bounded derivatives. Their boundary values are given by the jump relations.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (layer potentials (4.1) with kernel G^{+(I)}_{k_+}(., .; h_-), the ansatz (4.2) and the properties used in the proof of Theorem 4.2), citing [42] (Zhang & Chandler-Wilde, Lemmas 4.1-4.4).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Section 4 ([42, Lemmas 4.1, 4.4]): the upper ansatz, extended to `Γ` by the jump relation, is `BC¹` on a closed strip above `Γ`. -/
theorem upper_ansatz_strip_bc1 (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) :
    ∃ h : ℝ, fsup f < h ∧ ∃ Dup : R2 → (R2 →L[ℝ] ℂ),
      IsBC1On (stripPlus f h) (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x +
        (if f (x 0) < x 1 then 0 else φ (x 0) / 2)) Dup := by
  sorry

end RoughSurfaceScattering
