-- Prove2me | Theorems.hex_cb.hex_b1.Thm_RoughSurfaceScattering_layer_ansatz_upper_props
-- name    : RoughSurfaceScattering.layer_ansatz_upper_props
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T14:22:26.493381+00:00
-- url     : https://prove2.me/theorems/cbb129eb-cbfc-5440-872c-16dcd7c0f9f3
-- title:
--   Regularity, boundedness and UPRC of the upper layer ansatz
-- statement:
--   Let $f\in BC^{1,1}$, $k_+>0$, $0<\alpha<1$, $h_-<\inf f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$, and let $u_+=\mathcal D^+\varphi+\mathcal S^+\psi$ in $D^+$ (impedance Green's function $G_{k_+}^{+(I)}(\cdot,\cdot;h_-)$), with boundary values $u_+(s,f(s))=(\mathcal D^+\varphi+\mathcal S^+\psi)(s,f(s))+\varphi(s)/2$ on $\Gamma$, i.e. its trace from $D^+$. Then there are $h>\sup f$ and a continuous gradient field $Du_+$ such that:
--   - $u_+\in C^2(D^+)$ and $\Delta u_++k_+^2u_+=0$ in $D^+$;
--   - $u_+\in BC^1(\overline{D^+}\setminus U_h^+)$ with gradient $Du_+$;
--   - $u_+$ is bounded in $D^+$;
--   - $u_+$ satisfies the UPRC.
--
--   *Proof (paper).* Lemma 4.1 ([42, Lemma 4.4]) gives the $BC^1$ regularity up to $\Gamma$, and the jump relation (4.19) identifies the trace. The Helmholtz equation, boundedness and the radiation condition are properties of $G^{+(I)}$ ([42], (2.6)).
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4: layer ansatz (4.15) for the TSP, Lemma 4.1 ([42, Lemma 4.4]) and the jump relations (4.19)-(4.20) of [42, Lemma 4.1] (Zhang & Chandler-Wilde).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Section 4 (Lemma 4.1 and the jump relations (4.19)): the upper field of the layer ansatz,
`u₊ = 𝒟⁺φ + 𝒮⁺ψ` in `D^+`, extended to `Γ` by its trace `𝒟⁺φ + 𝒮⁺ψ + φ/2`, is `C²` and solves the
Helmholtz equation in `D^+`, is `BC¹` on a strip `closure(D^+) \ U_h^+`, is bounded, and
satisfies the UPRC. -/
theorem layer_ansatz_upper_props (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) :
    ∃ h : ℝ, fsup f < h ∧ ∃ Dup : R2 → (R2 →L[ℝ] ℂ),
      ContDiffOn ℝ 2 (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x +
        (if f (x 0) < x 1 then 0 else φ (x 0) / 2)) (Dplus f) ∧
      IsBC1On (stripPlus f h) (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x +
        (if f (x 0) < x 1 then 0 else φ (x 0) / 2)) Dup ∧
      IsHelmholtzOn (Dplus f) kp (fun x => doubleLayer f kp hm 1 φ x +
        singleLayer f kp hm 1 ψ x + (if f (x 0) < x 1 then 0 else φ (x 0) / 2)) ∧
      (∃ C : ℝ, ∀ x ∈ Dplus f, ‖doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x +
        (if f (x 0) < x 1 then 0 else φ (x 0) / 2)‖ ≤ C) ∧
      IsUPRC (Dplus f) kp (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x +
        (if f (x 0) < x 1 then 0 else φ (x 0) / 2)) := by
  sorry

end RoughSurfaceScattering
