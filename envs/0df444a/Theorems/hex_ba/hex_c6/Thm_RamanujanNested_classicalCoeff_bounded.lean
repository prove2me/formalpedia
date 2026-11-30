-- Prove2me | Theorems.hex_ba.hex_c6.Thm_RamanujanNested_classicalCoeff_bounded
-- name    : RamanujanNested.classicalCoeff_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:53:28.82943+00:00
-- url     : https://prove2.me/theorems/bac667b0-fd05-4ced-9a7d-76608622897f
-- title:
--   Ramanujan Nested: classical Coeff bounded
-- statement:
--   Specialized to the canonical seed `T = 1` (matching `truncRadical`).
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/UnboundedChain.lean#L123-L125
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/UnboundedChain.lean#L123-L125

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Definitions.hex_bc.hex_ff.Def_RamanujanNested_IdentityChain
public import Mathlib
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.classicalCoeff_bounded {N : ℝ} (hN : 1 ≤ N) (d : ℕ) :
    0 ≤ truncRadical (classicalCoeff N) d ∧ truncRadical (classicalCoeff N) d ≤ N := by sorry
