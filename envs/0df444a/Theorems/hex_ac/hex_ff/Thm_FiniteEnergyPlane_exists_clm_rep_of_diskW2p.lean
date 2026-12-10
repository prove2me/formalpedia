-- Prove2me | Theorems.hex_ac.hex_ff.Thm_FiniteEnergyPlane_exists_clm_rep_of_diskW2p
-- name    : FiniteEnergyPlane.exists_clm_rep_of_diskW2p
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-08T16:39:34.975639+00:00
-- url     : https://prove2.me/theorems/acffcb69-8131-578f-a6e7-b971c1806eb1
-- title:
--   Elements of $W^{2,4}_T$ on the unit disk have $C^1$ representatives depending linearly and boundedly on the element
-- statement:
--   Let $D\subset\mathbb{C}$ be the open unit disk with Lebesgue measure, $\bar D$ the closed unit disk and $V=\mathbb{R}^4$. Given $e:\mathbb{C}\to V$ and $c_0:\mathbb{R}\to\mathbb{C}$, let $T_t=\operatorname{range}De(c_0(t))$, let $W^{2,4}_T\subset L^4(D)^3$ be the closure of the span of the $L^4$ 2-jets $(\eta,D\eta,D^2\eta)$ of the maps $\eta$ smooth on $\bar D$ with $\eta(e^{2\pi it})\in T_t$ for all $t$, and $W^{1,4}\subset L^4(D)^2$ the closure of the span of the 1-jets $(g,Dg)$ of the maps $g$ smooth on $\bar D$ (definition `FiniteEnergyPlane_DiskSobolevJets`); both carry the norm of the product of $L^4$ spaces.
--
--   There are $C\ge0$ and, for every $z\in\mathbb{C}$, bounded linear maps $\mathrm{ev}_z:W^{2,4}_T\to V$ and $\mathrm{dev}_z:W^{2,4}_T\to\mathcal{L}(\mathbb{C},V)$, with $\|\mathrm{ev}_z\|\le C$ and $\|\mathrm{dev}_z\|\le C$ for $z\in\bar D$, such that for every $x=(x_0,x_1,x_2)\in W^{2,4}_T$:
--   * $z\mapsto \mathrm{ev}_z x$ is $C^1$ on $\bar D$, with derivative within $\bar D$ at $z\in\bar D$ equal to $\mathrm{dev}_z x$;
--   * $x_0=\mathrm{ev}_{(\cdot)}x$ and $x_1=D\big(\mathrm{ev}_{(\cdot)}x\big)$ almost everywhere on $D$;
--   * $\mathrm{ev}_{e^{2\pi it}}x\in T_t$ for every $t$.
--
--   Role: the continuous representative of a $W^{2,4}_T$ jet with its sup bounds, used to read off holomorphic disks and their boundary values from zeros of the Cauchy–Riemann operator on $W^{2,4}_T$ (Hofer 1993, Theorem 17).
--
--   **Formalization Note** $V=\mathbb{R}^4$ is `V 1`, $\bar D$ is `closedBall 0 1`, $e^{2\pi it}$ is `ccwLoop 1 t`, $T_t$ is `Set.range (fderiv ℝ e (c₀ t))`, $W^{2,4}_T$ is `diskW2p e c₀`, $W^{1,4}$ is `diskW1p`, $L^4$ 2-jets are `DiskJet2`, the measure on $D$ is `diskMeasure`, and $F_{\Phi,J}$ is `chartDbarMap Φ J`. $D(\mathrm{ev}_{(\cdot)}x)$ is `iteratedFDeriv ℝ 1 (fun z => ev z x)`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3, Theorem 17

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- continuous `C¹` representatives on `W^{2,4}_T`. There are a constant `C ≥ 0` and, for every
`z`, bounded linear maps `ev z : W^{2,4}_T → ℝ⁴` and `dev z : W^{2,4}_T → L(ℂ, ℝ⁴)`, with norms at most
`C` for `z` in the closed unit disk `D`, such that for every `x = (x₀, x₁, x₂) ∈ W^{2,4}_T` the map
`z ↦ ev z x` is `C¹` on `D` with derivative within `D` equal to `dev z x`, it agrees a.e. on the open
disk with `x₀`, its first derivative agrees a.e. with `x₁`, and its boundary value at `e^{2πit}` lies in
`range De(c₀ t)`. -/
theorem exists_clm_rep_of_diskW2p (e : ℂ → V 1) (c₀ : ℝ → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ev : ℂ → diskW2p e c₀ →L[ℝ] V 1,
      ∃ dev : ℂ → diskW2p e c₀ →L[ℝ] (ℂ →L[ℝ] V 1),
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖ev z‖ ≤ C ∧ ‖dev z‖ ≤ C) ∧
      ∀ x : diskW2p e c₀,
        ContDiffOn ℝ 1 (fun z => ev z x) (closedBall 0 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1,
          fderivWithin ℝ (fun z => ev z x) (closedBall 0 1) z = dev z x) ∧
        (((x : DiskJet2).1 : ℂ → V 1) =ᵐ[diskMeasure] fun z => ev z x) ∧
        (((x : DiskJet2).2.1 : ℂ → ℂ [×1]→L[ℝ] V 1) =ᵐ[diskMeasure]
          iteratedFDeriv ℝ 1 (fun z => ev z x)) ∧
        ∀ t, ev (ccwLoop 1 t) x ∈ Set.range (fderiv ℝ e (c₀ t)) := by
  sorry

end FiniteEnergyPlane
