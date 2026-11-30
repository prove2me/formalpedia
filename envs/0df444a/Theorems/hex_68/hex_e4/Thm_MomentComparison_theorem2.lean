-- Prove2me | Theorems.hex_68.hex_e4.Thm_MomentComparison_theorem2
-- name    : MomentComparison.theorem2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T11:22:12.663557+00:00
-- url     : https://prove2.me/theorems/68e4502e-bdf9-4add-8545-ddbe4cffc582
-- title:
--   Moment Comparison: theorem2
-- statement:
--   Theorem 2 of Ivanisvili–Xie, *Grokability in five inequalities*.
--
--   Source: https://github.com/XinyuanXie-hub/MomentComparison/blob/30aae604e14c2e7a22e5eb3bcd3cfd6d02f61772/Solution.lean#L11-L12
-- source:
--   https://github.com/XinyuanXie-hub/MomentComparison/blob/30aae604e14c2e7a22e5eb3bcd3cfd6d02f61772/Solution.lean#L11-L12

module
public import Definitions.hex_15.hex_1b.Def_MomentComparison_Lower
public import Definitions.hex_d6.hex_d3.Def_MomentComparison_Upper
public import Definitions.hex_16.hex_8c.Def_MomentComparison_Solution
set_option autoImplicit true
@[expose] public section
public section
open MomentComparison

theorem MomentComparison.theorem2 : Real.sqrt 3 ≤ Cstar ∧ Cstar ≤ upperBase := by sorry
