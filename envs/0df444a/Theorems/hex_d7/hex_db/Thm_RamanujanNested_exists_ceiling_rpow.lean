-- Prove2me | Theorems.hex_d7.hex_db.Thm_RamanujanNested_exists_ceiling_rpow
-- name    : RamanujanNested.exists_ceiling_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:55:10.834024+00:00
-- url     : https://prove2.me/theorems/d7db5bb2-3b71-4407-bed2-0b5e82a864d3
-- title:
--   Ramanujan Nested: exists ceiling rpow
-- statement:
--   **A concrete compatible ceiling always exists**, for any `n ≥ 2` and
--   `A ≥ 0`: `r = A + 2` works. The one place this file converts between `rpow`
--   and ordinary `pow`: `(r^n)^(1/n) = r` for `r ≥ 0` (`Real.rpow_natCast` +
--   `Real.rpow_mul` + `Real.rpow_one`), combined with the elementary polynomial
--   bound `(A+2)^n ≥ (A+2)^2 ≥ A(A+2)+1` (the first step since `A+2 ≥ 1` and
--   `n ≥ 2`, the second by direct expansion).
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/NthRootChain.lean#L115-L132
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/NthRootChain.lean#L115-L132

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Mathlib
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.exists_ceiling_rpow {n : ℕ} (hn : 2 ≤ n) {A : ℝ} (hA : 0 ≤ A) :
    ∃ r : ℝ, 0 ≤ r ∧ 1 ≤ r ∧ (1 + A * r) ^ (1 / (n : ℝ)) ≤ r := by sorry
