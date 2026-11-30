-- Prove2me | Theorems.hex_7e.hex_5c.Thm_FiniteEnergyPlane_exists_gauge_of_hasLoopWind
-- name    : FiniteEnergyPlane.exists_gauge_of_hasLoopWind
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-28T10:21:22.627061+00:00
-- url     : https://prove2.me/theorems/7e5cf752-b105-4b0f-8757-639d75f1e56f
-- title:
--   A smooth nowhere-vanishing gauge turning a loop of winding number $k$ into $e^{2\pi ikt}$ up to real factors
-- statement:
--   Let $\varphi:\mathbb{R}\to\mathbb{C}\setminus\{0\}$ be a smooth $1$-periodic loop of winding number $k\ge0$. Then there is a smooth function $g:\mathbb{C}\to\mathbb{C}\setminus\{0\}$ such that for every $t\in\mathbb{R}$
--   $$\varphi(t)=s(t)\,g(e^{2\pi it})\,e^{2\pi ikt}\qquad\text{for some real } s(t)\ne0 .$$
--
--   Role: multiplication by $g$ identifies boundary conditions $w(e^{2\pi it})\in\mathbb{R}\,e^{2\pi ikt}$ with $w(e^{2\pi it})\in\mathbb{R}\,\varphi(t)$, so a loop of real lines of winding $k$ can be replaced by the model loop $\mathbb{R}\,\zeta^k$.
--
--   **Formalization Note** $g$ is `ContDiff ℝ ∞` on all of $\mathbb{C}$ and nonzero everywhere, the winding number is `HasLoopWind`, and $e^{2\pi it}$ is `ccwLoop 1 t`, so $e^{2\pi ikt}$ is `ccwLoop 1 t ^ k`.
-- source:
--   Standard; used in H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorems 12 and 15 (ingredient of the solvability statement)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `φ` be a smooth loop in `ℂ \ {0}` with winding number `k ≥ 0`. There is a smooth
nowhere-vanishing `g : ℂ → ℂ` such that, for every `t`, `φ(t)` is a nonzero real multiple of
`g(e^{2πit}) e^{2πikt}`. -/
theorem exists_gauge_of_hasLoopWind (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℕ)
    (hk : HasLoopWind φ k) :
    ∃ g : ℂ → ℂ, ContDiff ℝ ∞ g ∧ (∀ ζ, g ζ ≠ 0) ∧
      ∀ t : ℝ, ∃ s : ℝ, s ≠ 0 ∧ φ t = s • (g (ccwLoop 1 t) * ccwLoop 1 t ^ k) := by
  sorry

end FiniteEnergyPlane
