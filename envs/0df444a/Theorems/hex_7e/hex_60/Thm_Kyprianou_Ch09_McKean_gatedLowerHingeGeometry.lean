-- Prove2me | Theorems.hex_7e.hex_60.Thm_Kyprianou_Ch09_McKean_gatedLowerHingeGeometry
-- name    : Kyprianou.Ch09.McKean.gatedLowerHingeGeometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T21:53:08.216535+00:00
-- url     : https://prove2.me/theorems/7e603cb3-b2ae-5bb4-bb6b-bfbbc1d89ea2
-- title:
--   Gated lower-hinge restart comparison
-- statement:
--   Split the running infimum at the possible stop; the residual hinge agrees before strict lower passage, and is dominated in general.
-- source:
--   Kyprianou (2006), Chapter 9.

import Mathlib.Analysis.SpecialFunctions.Exp

open Filter Set
open scoped NNReal Topology
set_option autoImplicit false

/-- The actual lower running-infimum payoff dominates its restarted
version at every prior time. It is exactly the restarted payoff at
every time no later than the barrier strategy. -/

theorem Kyprianou.Ch09.McKean.gatedLowerHingeGeometry (f : ℝ≥0 → ℝ) (z : ℝ) (S T : WithTop ℝ≥0)
    (hT : 0 < T) (hf : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hBelow : BddBelow (f '' {t : ℝ≥0 | (t : WithTop ℝ≥0) ≤ T})) :
    let t := S.untopD (0 : ℝ≥0)
    let I := sInf (f '' {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ T})
    let I' := f t + sInf ((fun u : ℝ≥0 => f (t+u)-f t) ''
      {u : ℝ≥0 | (u : WithTop ℝ≥0) ≤ T-(t : WithTop ℝ≥0)})
    let τ := sInf {r : WithTop ℝ≥0 | ∃ u : ℝ≥0, 0 < u ∧ f u < z ∧ r = (u : WithTop ℝ≥0)}
    let g := fun y : ℝ => max (Real.exp z-Real.exp y) 0
    let V := if S < T then g I' else 0
    V ≤ g I ∧ (S ≤ τ → (S = ⊤ ∨ S ≠ T) → V = g I) := by sorry
