-- Prove2me | Theorems.hex_c4.hex_06.Thm_FiniteEnergyPlane_memLp_iteratedFDeriv_disk
-- name    : FiniteEnergyPlane.memLp_iteratedFDeriv_disk
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-08T18:00:25.711488+00:00
-- url     : https://prove2.me/theorems/c4062247-570f-541a-8be5-872281d55a38
-- title:
--   Derivatives of a map smooth on the closed disk lie in L^4 of the disk
-- statement:
--   Let $X$ be a real normed space and $g:\mathbb{C}\to X$ be $C^n$ on the closed unit disk $\bar D$ (in the sense of derivatives within $\bar D$), $n\in\mathbb{N}\cup\{\infty,\omega\}$. Then for every $m\le n$ the $m$-th derivative $D^mg$ belongs to $L^4$ of the open unit disk $D$ with Lebesgue measure.
--
--   Role: every jet of a map smooth on $\bar D$ is an honest $L^4$ class, so `diskLpOrZero` of it is its class and not the junk value $0$.
--
--   **Formalization Note** $C^n$ on $\bar D$ is `ContDiffOn ℝ n g (closedBall 0 1)`; $D^mg$ is `iteratedFDeriv ℝ m g` (the full derivative, not the one within $\bar D$); the measure is `diskMeasure` (Lebesgue measure restricted to `ball 0 1`) from `FiniteEnergyPlane_DiskSobolevJets`.
-- source:
--   Standard real analysis; used for Hofer, Invent. Math. 114 (1993), Theorem 17

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Derivatives of a map smooth on the closed disk are in `L⁴` of the open disk. -/
theorem memLp_iteratedFDeriv_disk {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : ℂ → X} {n : WithTop ℕ∞} (hg : ContDiffOn ℝ n g (closedBall 0 1)) {m : ℕ}
    (hm : (m : WithTop ℕ∞) ≤ n) : MemLp (iteratedFDeriv ℝ m g) 4 diskMeasure := by
  sorry

end FiniteEnergyPlane
