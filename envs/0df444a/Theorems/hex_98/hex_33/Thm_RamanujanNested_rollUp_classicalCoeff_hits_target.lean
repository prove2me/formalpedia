-- Prove2me | Theorems.hex_98.hex_33.Thm_RamanujanNested_rollUp_classicalCoeff_hits_target
-- name    : RamanujanNested.rollUp_classicalCoeff_hits_target
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:53:34.760188+00:00
-- url     : https://prove2.me/theorems/9833427a-e064-4b49-b9db-b1d8b4ee06db
-- title:
--   Ramanujan Nested: roll Up classical Coeff hits target
-- statement:
--   **The exact rolling identity at the `rollUp` level.** Seeding the tail at
--   `T = N+d` (Algorithm 3's `R_{d+1} = N+d`) makes the truncated radical hit `N`
--   exactly at every depth `d` — this is `IdentityChain.lean`'s closed form
--   restated as a `rollUp`-level equation (rather than the pointwise recursion on
--   `chainClosedForm`), so it can be combined with `Monotone.lean`'s
--   `rollUp_mono_seed` below. Proved directly by induction on `d`, mirroring
--   `rollUp_classicalCoeff_bounded`'s shift trick but for an exact equality.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/UnboundedChain.lean#L134-L156
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/UnboundedChain.lean#L134-L156

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Definitions.hex_bc.hex_ff.Def_RamanujanNested_IdentityChain
public import Mathlib
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.rollUp_classicalCoeff_hits_target :
    ∀ (d : ℕ) (N : ℝ), 1 ≤ N → rollUp (classicalCoeff N) (N + (d : ℝ)) d = N := by sorry
