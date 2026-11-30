-- Prove2me | Theorems.hex_48.hex_e3.Thm_RamanujanNested_limitVal_functional_eq
-- name    : RamanujanNested.limitVal_functional_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:54:18.972291+00:00
-- url     : https://prove2.me/theorems/48e3aa30-6995-5b09-9857-4c68a361db9a
-- title:
--   Ramanujan Nested: limit Val functional eq
-- statement:
--   **The functional equation.** `L(N) = √(1 + (N-1)·L(N+1))`, obtained by
--   passing the exact per-depth identity `step_identity` to the limit `d → ∞` on
--   both sides: the shifted sequence `d ↦ truncRadical (classicalCoeff N) (d+1)`
--   has the same limit `L(N)` as the original (via `tendsto_succ_atTop`), and
--   also equals (pointwise, exactly) `d ↦ √(1+(N-1)·truncRadical (classicalCoeff
--   (N+1)) d)`, which tends to `√(1+(N-1)·L(N+1))` by continuity of `√` and of
--   the affine map — equate the two limits.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/HerschfeldClosure.lean#L97-L112
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/HerschfeldClosure.lean#L97-L112

module
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Mathlib
public import Definitions.hex_38.hex_00.Def_RamanujanNested_HerschfeldClosure
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology

theorem RamanujanNested.limitVal_functional_eq {N : ℝ} (hN : 2 ≤ N) :
    limitVal N = Real.sqrt (1 + (N - 1) * limitVal (N + 1)) := by sorry
