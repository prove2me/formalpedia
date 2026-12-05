-- Prove2me | Theorems.hex_98.hex_3c.Thm_Kyprianou_Ch08_StageB_lastExitNonpositiveInitialV1
-- name    : Kyprianou.Ch08.StageB.lastExitNonpositiveInitialV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:24:49.47201+00:00
-- url     : https://prove2.me/theorems/983cb39b-e4ad-5c78-b8f5-f1c22063243b
-- title:
--   Evaluate the last-exit potential integral on nonpositive starting reserves
-- statement:
--   Evaluate the last-exit potential integral on nonpositive starting reserves.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.lastExitNonpositiveInitialV1 (ψ W₀ Wq : ℝ → ℝ) (d q y : ℝ)
    (hq : 0 < q) (hy : y ≤ 0) (hW₀ : IsQScale ψ 0 W₀) (hWq : IsQScale ψ q Wq)
    (hφp : 0 ≤ Phi ψ q) (hφ : Phi ψ 0 < Phi ψ q)
    (hψφ : ψ (Phi ψ q) = q) :
    q * (∫ x in Ici (0 : ℝ), unrestrictedPotentialDensity ψ q Wq (x-y) * (d * W₀ x)) =
      d * deriv (Phi ψ) q * Real.exp (Phi ψ q * y) := by sorry
