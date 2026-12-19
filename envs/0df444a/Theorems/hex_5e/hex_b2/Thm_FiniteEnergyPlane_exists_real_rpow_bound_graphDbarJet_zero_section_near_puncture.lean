-- Prove2me | Theorems.hex_5e.hex_b2.Thm_FiniteEnergyPlane_exists_real_rpow_bound_graphDbarJet_zero_section_near_puncture
-- name    : FiniteEnergyPlane.exists_real_rpow_bound_graphDbarJet_zero_section_near_puncture
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-18T09:25:57.714027+00:00
-- url     : https://prove2.me/theorems/5eb2e1e1-4fad-53ac-a597-a411091ba219
-- title:
--   The zero-section graph Cauchy--Riemann jet vanishes at a power rate at each puncture, with two parameter derivatives
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level with contact planes $\xi$, $\tilde J$ the symplectization almost complex structure induced by a complex structure on $\xi$, and $e$ a map from $\mathbb{C}$ into $\mathbb{R}^4$, $\rho\in\mathbb{R}$, $z_0\in\mathbb{C}$. Let $\Lambda$ be a real normed space and $p\mapsto J_p$ a family of endomorphism fields with $(p,y)\mapsto J_p(y)$ of class $C^\infty$; fix $p_0\in\Lambda$ such that $J_{p_0}$ is a $d\lambda_0$-compatible complex structure on $\xi$.
--
--   Let $\Gamma_0\subset\mathbb{C}$ be finite and $u_0$ a finite-energy $\tilde J_{p_0}$-holomorphic disk with punctures $\Gamma_0$ and boundary loop in $e(B_\rho)$ winding once around $e(z_0)$ (`IsDiskCurve`). Let $\Phi$ be a graph chart of width $c$ around $(\Gamma_0,u_0)$ (the definition `FiniteEnergyPlane_GraphChart`), $w(z)=\prod_{z_j\in\Gamma_0}|z-z_j|$, and
--   $$j_p(z)=j_{\Phi,\tilde J_p}(z,0,0,0)\in\mathbb{C}\times\mathcal L^1$$
--   the pointwise weighted graph Cauchy–Riemann jet of the zero section, i.e. the weighted 1-jet $(wG,\,w\,D(wG))$ at $z$ of the fibre defect $G$ of the zero section of $\Phi$ with respect to $\tilde J_p$. Let $w_0\in\Gamma_0$ be a puncture at which $u_0$ has a nondegenerate negative end asymptotic to a periodic Reeb orbit $Q$ (along the cylindrical coordinates $(s,t)\mapsto w_0+e^{-2\pi(s+it)}$).
--
--   Then there are $\varepsilon>0$, $r>0$, $\beta>0$ and $K$ such that
--   $$\bigl\|D^k_p\,j_p(z)\bigr\|\le K\,|z-w_0|^{\beta}\qquad\text{for all }0<|z-w_0|<\varepsilon,\ p\in B(p_0,r),\ k=0,1,2.$$
--
--   Role: the jet of the zero section and its parameter derivatives vanish at a positive power rate at each puncture, uniformly in the parameter near $p_0$. This is the behaviour at the punctures behind the $L^4(w^{-2}dA)$ domination of the zero section's jet in the Fredholm setup of Theorem 1.15 of Hofer–Wysocki–Zehnder (1999) (`FiniteEnergyPlane.exists_dominated_graphDbarJet_zero_section_puncturedDisk`).
--
--   **Formalization Note** $J_p$ is `J : Λ → V 1 → V 1 →L[ℝ] V 1` with `ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2)` and `IsCompatibleXiStructure H (J p₀)`; $\tilde J_p$ is `Jtilde H (J p)`; the disk is `IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀`, the chart `IsGraphChart H e ρ Γ₀ u₀ c Φ`, and the end `IsNondegenerateEnd H u₀ (cylEndAt w₀) Q (-1)`. The jet is `graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0`, the bound is `‖iteratedFDeriv ℝ k (fun p => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0) p‖ ≤ K * ‖z - w₀‖ ^ β` (real power) for `k ≤ 2`, `z` with `0 < ‖z - w₀‖ < ε` and `p ∈ ball p₀ r`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, Properties of pseudoholomorphic curves in symplectizations III: Fredholm theory, in Topics in Nonlinear Analysis, Birkhäuser 1999, 381–475, § 11 (proof of Theorem 1.15), Section 11 (local model: chart $\Phi:\dot D\times B\to\mathbb{R}\times M$, graphs $v$, section $H(\tilde J,v)$, equations (86)-(91))

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- Hofer–Wysocki–Zehnder (1999), *Properties III*, § 11: decay of the zero-section graph
Cauchy–Riemann jet at a puncture. Let `u₀` be a `J̃_{p₀}`-holomorphic punctured disk with a
nondegenerate negative end at the puncture `w₀`, and `Φ` a graph chart around `u₀`. For some
`ε, r, β > 0` and `K`, at every `z` with `0 < |z - w₀| < ε` and every `p ∈ B(p₀, r)`, the jet
`J(p, z) = graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0` and its first two `p`-derivatives satisfy
`‖D^k_p J(p, z)‖ ≤ K |z - w₀|^β` (`k ≤ 2`, real power `β`). -/
theorem exists_real_rpow_bound_graphDbarJet_zero_section_near_puncture (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (z₀ : ℂ)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1)
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2)) (p₀ : Λ)
    (hJ₀ : IsCompatibleXiStructure H (J p₀)) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (c : ℝ) (Φ : ℂ × ℂ → V 1)
    (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) (w₀ : ℂ) (hw₀ : w₀ ∈ Γ₀) (Q : ReebOrbit H)
    (hQ : IsNondegenerateEnd H u₀ (cylEndAt w₀) Q (-1)) :
    ∃ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∃ β : ℝ, 0 < β ∧ ∃ K : ℝ, ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < ε →
      ∀ p ∈ ball p₀ r, ∀ k : ℕ, k ≤ 2 →
        ‖iteratedFDeriv ℝ k (fun p => graphDbarJet Φ (Jtilde H (J p)) Γ₀ z 0 0 0) p‖ ≤
          K * ‖z - w₀‖ ^ β := by
  sorry

end FiniteEnergyPlane
