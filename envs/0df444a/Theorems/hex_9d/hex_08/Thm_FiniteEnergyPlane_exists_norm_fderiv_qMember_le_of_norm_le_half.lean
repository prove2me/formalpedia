-- Prove2me | Theorems.hex_9d.hex_08.Thm_FiniteEnergyPlane_exists_norm_fderiv_qMember_le_of_norm_le_half
-- name    : FiniteEnergyPlane.exists_norm_fderiv_qMember_le_of_norm_le_half
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-14T11:32:03.770207+00:00
-- url     : https://prove2.me/theorems/9d08510b-53bf-45f3-a260-74809e33faf6
-- title:
--   Uniform weighted $C^1$ bound of the plane maps of small zeros on the disc $|z| \le 1/2$
-- statement:
--   Here $\bar J$, $J_\infty$, $S_\infty$ form a standard tube structure of radius $\rho$ and decay rate $b$ (`IsStdTubeStructure`, `FiniteEnergyPlane_Tube`); $\delta < 0$, $\delta_T \in (\max(\delta, -2\pi), 0)$; $\chi_T$, $\chi_N$ are slope weights with slopes $(\pi, 2\pi + \delta_T)$ and $(\pi, \delta)$, and $\beta$ is a left cut-off (`IsSlopeWeight`, `IsLeftCutoff`, `FiniteEnergyPlane_TubeFamily`). `qMember` and `qFamily` are the plane maps of `FiniteEnergyPlane_QMember`.
--
--   There are $\varepsilon > 0$ and $K \ge 0$ such that for every $x \in \mathrm{QDom}$ with $\|x\| < \varepsilon$ and $\mathrm{qMap}\ \bar J\ \chi_T\ \chi_N\ \beta\ x = 0$, and every $z \in \mathbb{C}$ with $|z| \le 1/2$, with $G = \mathrm{qMember}\ \chi_T\ \chi_N\ \beta\ x$,
--   $$\|DG_1(z) - \mathrm{id}\| \le K\,\|x\|, \qquad (1 + |z|)^{1 - \delta/2\pi}\,\|DG_2(z)\| \le K\,\|x\|.$$
--
--   **Role.** A property of the plane maps of the weighted cylinder unknowns near $0$, for statements about $\bar J$-holomorphic planes near $\mathbb{C} \times \{0\}$ and their families.
-- source:
--   Normal form near a fast plane, toward U. Hryniewicz, Fast finite-energy planes in symplectizations and applications, Trans. AMS 364 (2012), arXiv:0812.4076, Section 6 (Lemmas 6.10, 6.20); cylinder conventions of C. Wendl, Lectures on Holomorphic Curves in Symplectic and Contact Geometry, arXiv:1011.1690, Ch. 4

import Definitions.hex_02.hex_f2.Def_FiniteEnergyPlane_QMember

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set CauchyRiemannIndex
open scoped ContDiff ENNReal Real

/-- On the disc `‖z‖ ≤ 1/2`, the plane maps of zeros of `qMap` near `0` satisfy a uniform weighted `C¹`
estimate, linear in the unknown: `‖dψ - id‖ ≤ K ‖x‖` and `(1 + |z|)^{1 - δ/2π} ‖dv‖ ≤ K ‖x‖`. -/
theorem exists_norm_fderiv_qMember_le_of_norm_le_half (ρ b : ℝ) (hρ : 0 < ρ) (hb : 0 < b)
    (Jbar : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (Jinf : ℝ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
    (Sinf : ℝ → Mat 1) (hstd : IsStdTubeStructure ρ b Jbar Jinf Sinf)
    (δ δT : ℝ) (hδ : δ < 0) (hδT : δT ∈ Set.Ioo (max δ (-(2 * π))) 0)
    (χT χN β : ℝ → ℝ) (hχT : IsSlopeWeight χT π (2 * π + δT)) (hχN : IsSlopeWeight χN π δ)
    (hβ : IsLeftCutoff β) :
    ∃ ε > 0, ∃ K ≥ 0, ∀ x ∈ ball (0 : QDom) ε, qMap Jbar χT χN β x = 0 → ∀ z : ℂ, ‖z‖ ≤ 1 / 2 →
      ‖fderiv ℝ (fun z => (qMember χT χN β x z).1) z - ContinuousLinearMap.id ℝ ℂ‖ ≤ K * ‖x‖ ∧
      (1 + ‖z‖) ^ (1 - δ / (2 * π)) * ‖fderiv ℝ (fun z => (qMember χT χN β x z).2) z‖ ≤
        K * ‖x‖ := by
  sorry

end FiniteEnergyPlane
