-- Prove2me | Theorems.hex_87.hex_05.Thm_FiniteEnergyPlane_exists_slice_close_of_contDiffOn
-- name    : FiniteEnergyPlane.exists_slice_close_of_contDiffOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T17:09:20.953113+00:00
-- url     : https://prove2.me/theorems/8705ba1b-0062-52cd-a7d3-ce8b3f5127b3
-- title:
--   Slices of a C^1 one-parameter family are uniformly C^1-close to the time-zero slice
-- statement:
--   Let $E,F$ be real normed spaces, $K\subset E$ a compact set of unique differentiability (for instance a closed ball), $\varepsilon>0$, and $\Phi:\mathbb{R}\times E\to F$ of class $C^1$ on $(-\varepsilon,\varepsilon)\times K$. Then for every $\delta>0$ there is $\varepsilon'$ with $0<\varepsilon'\le\varepsilon$ such that for all $\tau\in(-\varepsilon',\varepsilon')$ and $z\in K$
--   $$\|\Phi(\tau,z)-\Phi(0,z)\|\le\delta\qquad\text{and}\qquad\big\|D_K\Phi(\tau,\cdot)(z)-D_K\Phi(0,\cdot)(z)\big\|\le\delta,$$
--   where $D_K g(z)$ is the derivative of $g$ within $K$ at $z$.
--
--   Role: the slices of a $C^1$ one-parameter family are uniformly $C^1$-close to the time-zero slice for small parameters; used to make the members of a family of disks $C^1$-close to the initial disk.
--
--   **Formalization Note** $C^1$ is `ContDiffOn ℝ 1 Φ (Set.Ioo (-ε) ε ×ˢ K)`, the hypotheses on $K$ are `IsCompact K` and `UniqueDiffOn ℝ K`, and $D_K g(z)$ is `fderivWithin ℝ g K z`.
-- source:
--   Standard

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Operator.NormedSpace

namespace FiniteEnergyPlane

open Metric

/-- Slices of a `C¹` one-parameter family are uniformly `C¹`-close to the time-zero slice. Let `K` be a
compact set of unique differentiability and `Φ` a `C¹` map on `(-ε, ε) × K`. For every `δ > 0` there is
`ε' ∈ (0, ε]` such that for `|τ| < ε'` and `z ∈ K` the values `Φ (τ, z)`, `Φ (0, z)` and the derivatives
within `K` of the slices `Φ (τ, ·)`, `Φ (0, ·)` at `z` are `δ`-close. -/
theorem exists_slice_close_of_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Set E) (hK : IsCompact K) (hKu : UniqueDiffOn ℝ K)
    (ε : ℝ) (hε : 0 < ε) (Φ : ℝ × E → F) (hΦ : ContDiffOn ℝ 1 Φ (Set.Ioo (-ε) ε ×ˢ K))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε' > 0, ε' ≤ ε ∧ ∀ τ ∈ Set.Ioo (-ε') ε', ∀ z ∈ K, ‖Φ (τ, z) - Φ (0, z)‖ ≤ δ ∧
      ‖fderivWithin ℝ (fun z => Φ (τ, z)) K z - fderivWithin ℝ (fun z => Φ (0, z)) K z‖ ≤ δ := by
  sorry

end FiniteEnergyPlane
