-- Prove2me | Theorems.hex_ba.hex_59.Thm_RoughSurfaceScattering_mop_solvable
-- name    : RoughSurfaceScattering.mop_solvable
-- status  : Open
-- author  : @もち
-- created : 2026-11-27T07:09:35.554891+00:00
-- url     : https://prove2.me/theorems/ba59f218-8ba3-4a46-9a90-61709057f46f
-- title:
--   Solvability of the boundary integral system $M\chi=G$ (Theorem 4.2 and Lemma 4.1)
-- statement:
--   Under (2.2), for $h_-<f^-\le f^+<h_+$ and $g_1\in BC^{1,\alpha}(\Gamma)$, $g_2\in BC^{0,\alpha}(\Gamma)$ with $0<\alpha<1$, the system (4.3)
--   $$\begin{pmatrix}K^+_{k_+,h_-}-\mu^{-1}K^-_{k_-,h_+}+\frac{1+\mu}{2\mu}I & S^+_{k_+,h_-}-\mu^{-1}S^-_{k_-,h_+}\\ T^-_{k_-,h_+}-T^+_{k_+,h_-} & K'^-_{k_-,h_+}-K'^+_{k_+,h_-}+I\end{pmatrix}\begin{pmatrix}\varphi\\\psi\end{pmatrix}=\begin{pmatrix}g_1\\g_2\end{pmatrix}$$
--   has a solution with $\varphi\in BC^{1,\alpha}(\Gamma)$ and $\psi\in BC^{0,\alpha}(\Gamma)$.
--   *Proof (paper).* $M$ is injective on $[BC(\Gamma)]^2$ by Theorem 4.2, and hence bijective by the results of [42, Section 4.3]. Lemma 4.1 ([42, Lemma 4.5]) upgrades the regularity of the solution.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4, eqs. (4.1)-(4.4), Lemma 4.1, Theorem 4.2 and Theorem 4.3, PDF pp. 14-17 (M injective by Theorem 4.2, hence bijective on [BC(Γ)]^2 by [42, Section 4.3]; regularity by Lemma 4.1 = [42, Lemma 4.5]).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

theorem mop_solvable (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ) (hpar : ParamCond kp km μ)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ) (hhm : hm < finf f) (hhp : fsup f < hp)
    (g1 g2 : ℝ → ℂ) (hg1 : IsBC1AlphaGam f α g1) (hg2 : IsBC0AlphaGam f α g2) :
    ∃ φ ψ : ℝ → ℂ, IsBC1AlphaGam f α φ ∧ IsBC0AlphaGam f α ψ ∧
      Mop f kp km μ hm hp φ ψ = (g1, g2) := by sorry

end RoughSurfaceScattering
