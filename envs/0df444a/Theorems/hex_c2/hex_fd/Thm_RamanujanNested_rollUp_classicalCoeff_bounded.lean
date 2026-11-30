-- Prove2me | Theorems.hex_c2.hex_fd.Thm_RamanujanNested_rollUp_classicalCoeff_bounded
-- name    : RamanujanNested.rollUp_classicalCoeff_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:53:29.658415+00:00
-- url     : https://prove2.me/theorems/c2fdf716-7ffe-4753-b64c-9d6ce156135d
-- title:
--   Ramanujan Nested: roll Up classical Coeff bounded
-- statement:
--   **Moving-ceiling boundedness.** Unlike `Bounds.lean`, no fixed `A` bounds
--   `classicalCoeff N`. Instead, the bound *moves*: at depth `d`, the truncation
--   is bounded by `N` itself, because peeling one layer trades `N` for `N+1` on
--   a family with one fewer layer — proven by induction on `d`, quantifying `N`
--   inside the induction (same pattern as `Bounds.lean`/`Monotone.lean`, for the
--   same reason: the inductive step needs the claim for the *shifted* family).
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/UnboundedChain.lean#L87-L120
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/UnboundedChain.lean#L87-L120

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Definitions.hex_bc.hex_ff.Def_RamanujanNested_IdentityChain
public import Mathlib
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.rollUp_classicalCoeff_bounded :
    ∀ (d : ℕ) (N T : ℝ), 1 ≤ N → 0 ≤ T → T ≤ N →
      0 ≤ rollUp (classicalCoeff N) T d ∧ rollUp (classicalCoeff N) T d ≤ N := by sorry
