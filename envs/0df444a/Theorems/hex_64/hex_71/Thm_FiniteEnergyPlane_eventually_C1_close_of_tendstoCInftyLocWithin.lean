-- Prove2me | Theorems.hex_64.hex_71.Thm_FiniteEnergyPlane_eventually_C1_close_of_tendstoCInftyLocWithin
-- name    : FiniteEnergyPlane.eventually_C1_close_of_tendstoCInftyLocWithin
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T12:38:52.271851+00:00
-- url     : https://prove2.me/theorems/64719ce1-c681-5abd-821c-82d29c4b3508
-- title:
--   C^∞ convergence on the closed disk gives eventual uniform C¹ closeness
-- statement:
--   Let $v_k,u:\mathbb{C}\to\mathbb{R}^4$ and assume $v_k\to u$ in $C^\infty$ on the closed unit disk $\bar D$, i.e. for every $m$ the $m$-th derivatives within $\bar D$ converge uniformly on $\bar D$. Then for every $\delta>0$, for all large $k$ and all $z\in\bar D$,
--   $$|v_k(z)-u(z)|\le\delta\quad\text{and}\quad\|Dv_k(z)-Du(z)\|\le\delta,$$
--   with derivatives within $\bar D$.
--
--   Role: one of the inputs of `FiniteEnergyPlane.eventually_image_eq_of_holoDisk_family`; it turns the $C^\infty$ convergence used there into the $C^1$ closeness used for disks.
--
--   **Formalization Note** The convergence is `TendstoCInftyLocWithin v u (closedBall 0 1) ∅` of `FiniteEnergyPlane_SpanningDisk`; $Dv_k(z)$ is `fderivWithin ℝ (v k) (closedBall 0 1) z`, and $\mathbb{R}^4$ is `V 1`.
-- source:
--   Elementary real analysis

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open Metric Filter

/-- If `v k → u` in `C^∞` on the closed unit disk (derivatives within the disk), then for every `δ > 0`,
eventually `v k` and its derivative within the disk are uniformly `δ`-close to `u` and its derivative on the
closed disk. -/
theorem eventually_C1_close_of_tendstoCInftyLocWithin (v : ℕ → ℂ → V 1) (u : ℂ → V 1)
    (hvu : TendstoCInftyLocWithin v u (closedBall 0 1) ∅) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ z ∈ closedBall (0 : ℂ) 1, ‖v k z - u z‖ ≤ δ ∧
      ‖fderivWithin ℝ (v k) (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ := by
  sorry

end FiniteEnergyPlane
