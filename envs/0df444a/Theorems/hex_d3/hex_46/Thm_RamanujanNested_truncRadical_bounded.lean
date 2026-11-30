-- Prove2me | Theorems.hex_d3.hex_46.Thm_RamanujanNested_truncRadical_bounded
-- name    : RamanujanNested.truncRadical_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:55:31.094877+00:00
-- url     : https://prove2.me/theorems/d346dbb1-c785-44ca-97bc-ff7a6d450bc3
-- title:
--   Ramanujan Nested: trunc Radical bounded
-- statement:
--   Applying `rollUp_bounded` with the canonical seed `T = 1`: every truncation
--   `truncRadical a N` (the paper's `R_1^{(N)}`) lies in `[0, r*]`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/Bounds.lean#L75-L78
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/Bounds.lean#L75-L78

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.truncRadical_bounded {A : ℝ} (hA : 0 ≤ A) (N : ℕ) (a : ℕ → ℝ)
    (ha_le : ∀ k, a k ≤ A) :
    0 ≤ truncRadical a N ∧ truncRadical a N ≤ rStar A := by sorry
