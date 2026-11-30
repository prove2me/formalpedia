-- Prove2me | Theorems.hex_90.hex_36.Thm_RamanujanNested_oscillatory_alpha_tenth_admissible
-- name    : RamanujanNested.oscillatory_alpha_tenth_admissible
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:58:18.717877+00:00
-- url     : https://prove2.me/theorems/90365f42-dabe-43bb-a45d-3f9757048216
-- title:
--   Ramanujan Nested: oscillatory alpha tenth admissible
-- statement:
--   Concrete instance: `α = 1/10`. The admissibility hypothesis of
--   `oscillatory_controlled_negative` is discharged by direct computation
--   (`rStar (1.1) ≤ 2`, so `1/rStar(1.1) ≥ 1/2 ≥ 1/10`), giving a fully closed
--   corollary with no remaining hypotheses on `α`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/Oscillatory.lean#L75-L90
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/Oscillatory.lean#L75-L90

module
public import Definitions.hex_8c.hex_dc.Def_RamanujanNested_ControlledNegative
public import Definitions.hex_a7.hex_ad.Def_RamanujanNested_Convergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Definitions.hex_14.hex_cc.Def_RamanujanNested_Oscillatory
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.oscillatory_alpha_tenth_admissible :
    (1 : ℝ) / 10 ≤ 1 / rStar (1 + 1 / 10) := by sorry
