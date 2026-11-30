-- Prove2me | Theorems.hex_96.hex_2b.Thm_FiniteEnergyPlane_lipschitzWith_of_closedBall_of_compl_ball
-- name    : FiniteEnergyPlane.lipschitzWith_of_closedBall_of_compl_ball
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-27T17:16:09.835145+00:00
-- url     : https://prove2.me/theorems/962ba8f4-387a-4097-86bd-6263cd99a84f
-- title:
--   Lipschitz on a closed ball and on the complement of the open ball implies globally Lipschitz
-- statement:
--   Let $E$ be a real normed space, $F$ a pseudometric space, $c\in E$, $r\in\mathbb{R}$ and $K\ge 0$. If $f:E\to F$ is $K$-Lipschitz on the closed ball $\bar B_r(c)$ and $K$-Lipschitz on the complement $E\setminus B_r(c)$ of the open ball, then $f$ is $K$-Lipschitz on all of $E$.
--
--   The constant is unchanged. The lemma joins Lipschitz bounds proved separately inside and outside a sphere, for instance for maps defined piecewise on the two sides.
--
--   **Formalization Note** `LipschitzOnWith K f (closedBall c r)` and `LipschitzOnWith K f (ball c r)ᶜ` imply `LipschitzWith K f`.
-- source:
--   Standard

import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.EMetricSpace.Lipschitz

namespace FiniteEnergyPlane

open Metric
open scoped NNReal

/-- A map on a real normed space that is `K`-Lipschitz on a closed ball and `K`-Lipschitz on the
complement of the corresponding open ball is `K`-Lipschitz everywhere. -/
theorem lipschitzWith_of_closedBall_of_compl_ball {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [PseudoMetricSpace F] {f : E → F} {K : ℝ≥0} (c : E) (r : ℝ)
    (h₁ : LipschitzOnWith K f (closedBall c r)) (h₂ : LipschitzOnWith K f (ball c r)ᶜ) :
    LipschitzWith K f := by
  sorry

end FiniteEnergyPlane
