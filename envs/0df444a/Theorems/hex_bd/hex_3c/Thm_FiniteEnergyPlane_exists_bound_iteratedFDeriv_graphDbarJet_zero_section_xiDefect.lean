-- Prove2me | Theorems.hex_bd.hex_3c.Thm_FiniteEnergyPlane_exists_bound_iteratedFDeriv_graphDbarJet_zero_section_xiDefect
-- name    : FiniteEnergyPlane.exists_bound_iteratedFDeriv_graphDbarJet_zero_section_xiDefect
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-18T10:11:01.092933+00:00
-- url     : https://prove2.me/theorems/bd3cc5ca-8da3-5a55-9942-48c195ad1660
-- title:
--   The zero-section graph Cauchy--Riemann jet is controlled by the contact-plane part of the zero section
-- statement:
--   We use the pointwise jet `graphDbarJet` of the definition `FiniteEnergyPlane_GraphChart` with no punctures: for a chart $\Psi:\mathbb{C}\times\mathbb{C}\to\mathbb{R}^4$ and a field $\tilde J$ of endomorphisms of $\mathbb{R}^4$, $j_{\Psi,\tilde J}=j^{\emptyset}_{\Psi,\tilde J}(0,0,0,0)=\bigl(G(0),\,DG(0)\bigr)$, where $G(q)=G_{\Psi,\tilde J}(q,0,0)$ is the fibre defect `graphDbarPoint` of the zero section at $q$ and $DG(0)$ its derivative in $q$ at $0$.
--
--   For a field $J:\mathbb{R}^4\to\operatorname{End}_{\mathbb{R}}(\mathbb{R}^4)$ let $\tilde J_J$ be the symplectization structure built from $J$ (the `Jtilde` of the setting). For $y\ne0$ put $W(y)=\tilde J_{\mathrm{id}}(y)-\tilde J_{0}(y)$, where $\mathrm{id}$ and $0$ are the constant fields; $W(y)$ is the projection onto the contact plane $\xi$ at the radial projection of $y$ along the Liouville and lifted Reeb directions.
--
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be strictly star-shaped, $\Lambda$ a real normed space, $(p,x)\mapsto J_p(x)$ smooth on $\Lambda\times\mathbb{R}^4$, $p_0\in\Lambda$ and $C\in\mathbb{R}$. Then there are $r>0$ and $M$ with the following property. Let $\Psi:\mathbb{C}\times\mathbb{C}\to\mathbb{R}^4$ be any map that is $C^2$ near $(0,0)$ with $\|D^k\Psi(0,0)\|\le C$ for $0\le k\le2$, $\|\Psi(0,0)\|\ge C^{-1}$ and $\|v\|\le C\,\|D\Psi(0,0)v\|$ for all $v\in\mathbb{C}^2$, and such that the fibre defect of the zero section for $\tilde J_{J_{p_0}}$ vanishes near $0$: $G_{\Psi,\tilde J_{J_{p_0}}}(q,0,0)=0$ for all $q$ near $0$. Put
--   $$\pi(q)=W\bigl(\Psi(q,0)\bigr)\,\partial_1\Psi(q,0),$$
--   the contact-plane part of the derivative of the zero section in the real direction. Then for every $p$ with $\|p-p_0\|<r$ and every $k\le2$,
--   $$\bigl\|D^k_p\, j_{\Psi,\tilde J_{J_p}}\bigr\|\le M\,\bigl(\|\pi(0)\|+\|D\pi(0)\|\bigr).$$
--
--   Role: with its companion statements, this gives `FiniteEnergyPlane.exists_real_rpow_bound_graphDbarJet_zero_section_near_puncture` (decay of the zero-section graph Cauchy–Riemann jet at a puncture, in the proof of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999)).
--
--   **Formalization Note**: $j_{\Psi,\tilde J_{J_p}}$ is `graphDbarJet Ψ (Jtilde H (J p)) ∅ 0 0 0 0` and $D^k_p$ is `iteratedFDeriv ℝ k` of `fun p => …` at `p`. The fibre defect is `graphDbarPoint Ψ (Jtilde H (J p₀)) (q, 0, 0)`, required to vanish `∀ᶠ q in 𝓝 0`. $\pi$ is `fun q : ℂ => (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Ψ (q, 0)) - Jtilde H (fun _ => 0) (Ψ (q, 0))) (fderiv ℝ Ψ (q, 0) (1, 0))` and $D\pi(0)$ is `fderiv ℝ π 0`. "$C^2$ near $(0,0)$" is `ContDiffAt ℝ 2 Ψ (0, 0)`, $D^k\Psi$ is `iteratedFDeriv ℝ k Ψ`, $D\Psi$ is `fderiv ℝ Ψ`. Smoothness of $J$ is `ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2)`; no compatibility of $J_p$ is assumed. $r$ and $M$ depend only on $H$, $J$, $p_0$ and $C$, not on $\Psi$.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15)

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: the zero-section graph Cauchy–Riemann
jet is controlled by the contact-plane part of the zero section. Let `(p, x) ↦ J p x` be smooth,
`p₀` a parameter and `C` a constant. There are `r > 0` and `M` with the following property. Let
`Ψ : ℂ × ℂ → V 1` be a chart that is `C²` at `(0, 0)`, with derivatives of order at most `2` at
`(0, 0)` bounded by `C`, `‖Ψ (0, 0)‖ ≥ C⁻¹` and `‖v‖ ≤ C ‖DΨ(0, 0) v‖`, and whose zero-section defect
for `J̃_{p₀} = Jtilde H (J p₀)` vanishes near `0`. Put
`π(q) = (J̃_{id} - J̃_0)(Ψ (q, 0)) (∂₁Ψ(q, 0))`, the contact-plane part of the derivative of the zero
section (`id` and `0` the constant fields). Then, for `p ∈ B(p₀, r)` and `k ≤ 2`, the unweighted jet
`graphDbarJet Ψ (Jtilde H (J p)) ∅ 0 0 0 0` satisfies
`‖D^k_p jet‖ ≤ M (‖π(0)‖ + ‖Dπ(0)‖)`. -/
theorem exists_bound_iteratedFDeriv_graphDbarJet_zero_section_xiDefect (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    (J : Λ → V 1 → V 1 →L[ℝ] V 1) (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (C : ℝ) :
    ∃ r > (0 : ℝ), ∃ M : ℝ, ∀ Ψ : ℂ × ℂ → V 1, ContDiffAt ℝ 2 Ψ (0, 0) →
      (∀ k ≤ 2, ‖iteratedFDeriv ℝ k Ψ (0, 0)‖ ≤ C) → C⁻¹ ≤ ‖Ψ (0, 0)‖ →
      (∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ Ψ (0, 0) v‖) →
      (∀ᶠ q in 𝓝 (0 : ℂ), graphDbarPoint Ψ (Jtilde H (J p₀)) (q, 0, 0) = 0) →
      ∀ p ∈ ball p₀ r, ∀ k : ℕ, k ≤ 2 →
        ‖iteratedFDeriv ℝ k (fun p => graphDbarJet Ψ (Jtilde H (J p)) ∅ 0 0 0 0) p‖ ≤
          M * (‖(fun q : ℂ => (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Ψ (q, 0)) -
                Jtilde H (fun _ => 0) (Ψ (q, 0))) (fderiv ℝ Ψ (q, 0) (1, 0))) 0‖ +
            ‖fderiv ℝ (fun q : ℂ => (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) (Ψ (q, 0)) -
                Jtilde H (fun _ => 0) (Ψ (q, 0))) (fderiv ℝ Ψ (q, 0) (1, 0))) 0‖) := by
  sorry

end FiniteEnergyPlane
