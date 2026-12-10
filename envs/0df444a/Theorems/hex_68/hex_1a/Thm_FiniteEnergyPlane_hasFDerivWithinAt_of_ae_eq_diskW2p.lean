-- Prove2me | Theorems.hex_68.hex_1a.Thm_FiniteEnergyPlane_hasFDerivWithinAt_of_ae_eq_diskW2p
-- name    : FiniteEnergyPlane.hasFDerivWithinAt_of_ae_eq_diskW2p
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T09:24:04.176065+00:00
-- url     : https://prove2.me/theorems/681affd2-123f-5bc8-b471-5d4c58479fd9
-- title:
--   Continuous representatives of $W^{2,4}_T$ jets on the unit disk are differentiable up to the boundary, with boundary values in $T_t$
-- statement:
--   Let $D\subset\mathbb{C}$ be the open unit disk with Lebesgue measure, $\bar D$ the closed unit disk and $V=\mathbb{R}^4$. Given $e:\mathbb{C}\to V$ and $c_0:\mathbb{R}\to\mathbb{C}$, let $T_t=\operatorname{range}De(c_0(t))$ and let $W^{2,4}_T\subset L^4(D)^3$ be the closure of the span of the $L^4$ 2-jets $(\eta,D\eta,D^2\eta)$ of the maps $\eta$ smooth on $\bar D$ with $\eta(e^{2\pi it})\in T_t$ for all $t$ (definition `FiniteEnergyPlane_DiskSobolevJets`).
--
--   For $z\in\mathbb{C}$ let $\mathrm{ev}_z:W^{2,4}_T\to V$ and $\mathrm{dev}_z:W^{2,4}_T\to\mathcal{L}(\mathbb{C},V)$ be bounded linear maps and let $C\in\mathbb{R}$. Assume that
--   * $\|\mathrm{dev}_z\|\le C$ for $z\in\bar D$;
--   * for every $x=(x_0,x_1,x_2)\in W^{2,4}_T$ the maps $z\mapsto\mathrm{ev}_zx$ and $z\mapsto\mathrm{dev}_zx$ are continuous on $\bar D$, and $x_0=\mathrm{ev}_{(\cdot)}x$, $x_1=\mathrm{dev}_{(\cdot)}x$ almost everywhere on $D$.
--
--   Then for every $x\in W^{2,4}_T$:
--   * $z\mapsto\mathrm{ev}_zx$ has derivative $\mathrm{dev}_zx$ within $\bar D$ at every $z\in\bar D$;
--   * $\mathrm{ev}_{e^{2\pi it}}x\in T_t$ for every $t$.
--
--   Role: continuous representatives of the value and first-derivative components of a $W^{2,4}_T$ jet are a $C^1$ map and its derivative, up to the boundary, with the prescribed boundary values. Reusable for any construction of such representatives.
--
--   **Formalization Note** $V$ is `V 1`, $\bar D$ is `closedBall 0 1`, $e^{2\pi it}$ is `ccwLoop 1 t`, $W^{2,4}_T$ is `diskW2p e c₀`, the measure on $D$ is `diskMeasure`. The component $x_1$ takes values in 1-multilinear maps and is compared with $\mathrm{dev}_zx$ through the identification `continuousMultilinearCurryFin1`.
-- source:
--   Standard; used for H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3, Theorem 17

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `ev z : W^{2,4}_T → ℝ⁴` and `dev z : W^{2,4}_T → L(ℂ, ℝ⁴)` be bounded linear maps, with
`‖dev z‖ ≤ C` on the closed unit disk `D̄`, such that for every `x = (x₀, x₁, x₂)` the maps
`z ↦ ev z x` and `z ↦ dev z x` are continuous on `D̄` and a.e. equal on the open disk to `x₀` and `x₁`.
Then for every `x` the map `z ↦ ev z x` has derivative `dev z x` within `D̄` at every `z ∈ D̄`, and its
value at `e^{2πit}` lies in `range De(c₀ t)`. -/
theorem hasFDerivWithinAt_of_ae_eq_diskW2p (e : ℂ → V 1) (c₀ : ℝ → ℂ) (C : ℝ)
    (ev : ℂ → diskW2p e c₀ →L[ℝ] V 1) (dev : ℂ → diskW2p e c₀ →L[ℝ] (ℂ →L[ℝ] V 1))
    (hdevn : ∀ z ∈ closedBall (0 : ℂ) 1, ‖dev z‖ ≤ C)
    (hevc : ∀ x, ContinuousOn (fun z => ev z x) (closedBall 0 1))
    (hdevc : ∀ x, ContinuousOn (fun z => dev z x) (closedBall 0 1))
    (hev : ∀ x : diskW2p e c₀, ∀ᵐ z ∂diskMeasure, (x : DiskJet2).1 z = ev z x)
    (hdev : ∀ x : diskW2p e c₀, ∀ᵐ z ∂diskMeasure,
      continuousMultilinearCurryFin1 ℝ ℂ (V 1) ((x : DiskJet2).2.1 z) = dev z x)
    (x : diskW2p e c₀) :
    (∀ z ∈ closedBall (0 : ℂ) 1,
      HasFDerivWithinAt (fun z => ev z x) (dev z x) (closedBall 0 1) z) ∧
    ∀ t, ev (ccwLoop 1 t) x ∈ Set.range (fderiv ℝ e (c₀ t)) := by
  sorry

end FiniteEnergyPlane
