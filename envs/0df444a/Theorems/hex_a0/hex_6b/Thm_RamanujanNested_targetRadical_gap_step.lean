-- Prove2me | Theorems.hex_a0.hex_6b.Thm_RamanujanNested_targetRadical_gap_step
-- name    : RamanujanNested.targetRadical_gap_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:56:07.746384+00:00
-- url     : https://prove2.me/theorems/a06b41d3-1973-483d-866a-b680e74793d7
-- title:
--   Ramanujan Nested: target Radical gap step
-- statement:
--   **One contraction step.** The gap to the target `t` shrinks by the factor
--   `ρ = targetCoeff t / t` at every layer — this is the algebraic heart of the
--   whole file: conjugate-multiply `t - √(t² - ρ·t·e)` to see the gap divides,
--   it doesn't just shrink by inspection.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/TargetRadical.lean#L70-L99
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/TargetRadical.lean#L70-L99

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Mathlib
public import Definitions.hex_06.hex_a5.Def_RamanujanNested_TargetRadical
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.targetRadical_gap_step {t T : ℝ} (ht : 1 ≤ t) (hT0 : 0 ≤ T) (hTt : T ≤ t) (d : ℕ) :
    t - rollUp (fun _ => targetCoeff t) T (d + 1) ≤
      (targetCoeff t / t) * (t - rollUp (fun _ => targetCoeff t) T d) := by sorry
