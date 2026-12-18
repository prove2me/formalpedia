-- Prove2me | Theorems.hex_57.hex_ba.Thm_PersuasionStopping_solvesR_of_solvesD
-- name    : PersuasionStopping.solvesR_of_solvesD
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T02:01:24.872064+00:00
-- url     : https://prove2.me/theorems/57ba2fd3-8128-5ff8-941b-63c1779d68b8
-- title:
--   A primal solution of the Lagrangian problem (D) solves the relaxed problem (R)
-- statement:
--   Consider the finite-state persuasion model $(\Theta,\bar T,\mu_0,U,V)$ under the standing assumptions ($\bar T>0$, $\mu_0\in\Delta(\Theta)$, $U,V$ bounded and Borel, $U$ convex in $\mu$ and weakly decreasing in $t$). The Lagrangian of the relaxed problem (R) is
--   $$L(f,\Lambda)=\int V\,df+\int_{[0,\bar T)} G(f)(t)\,\Lambda(dt),$$
--   where $G(f)$ is the obedience slack and $\Lambda$ ranges over finite positive Borel measures on $[0,\bar T)$. The problem (D) is $\sup_{f\in\Delta_{\mu_0}}\inf_{\Lambda} L(f,\Lambda)$ together with its dual $\inf_\Lambda\sup_f L(f,\Lambda)$.
--
--   If $f$ and $\Lambda$ solve (D), that is, $f$ attains the outer supremum and $\Lambda$ the outer infimum, then $f$ solves (R): $f\in\Delta_{\mu_0}$ satisfies (OC-C), and
--   $$\int V\,df'\le\int V\,df\qquad\text{for every feasible } f'.$$
--
--   This identifies the primal half of a solution of (D) with a solution of (R). The results on time-risk attitudes (Theorems 3 and 4 of the source) start from this identification.
-- source:
--   Koh, Sanguanmoo & Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, https://arxiv.org/abs/2406.12278v4, §2.2, the Lagrangian problem (D) and its relation to (R), p. 7

import Mathlib
import Definitions.hex_06.hex_78.Def_PersuasionStopping_Model

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PersuasionStopping

/-- A primal solution of the Lagrangian problem (D) solves the relaxed problem (R). -/
theorem solvesR_of_solvesD {Θ : Type} [Fintype Θ] (M : Model Θ) (hM : M.Standing)
    (f : Measure ((Θ → ℝ) × ℝ)) (Λ : Measure ℝ) (h : M.SolvesD f Λ) : M.SolvesR f := by sorry

end PersuasionStopping
