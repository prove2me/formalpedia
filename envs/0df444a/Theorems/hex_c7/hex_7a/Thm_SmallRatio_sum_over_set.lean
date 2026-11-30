-- Prove2me | Theorems.hex_c7.hex_7a.Thm_SmallRatio_sum_over_set
-- name    : SmallRatio.sum_over_set
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T21:25:43.385141+00:00
-- url     : https://prove2.me/theorems/c77a73a0-1637-5104-a79c-a4144f5a2f78
-- title:
--   Small Ratio: sum over set
-- statement:
--   Summing the small-ratio sums over a set `H` of residues gives `S_H(p)`.
--
--   Source: https://github.com/jkfarland-bot/SmallRatios/blob/7e757a973e1297239400c90182e1b507ea48b7c0/Solution.lean#L85-L87
-- source:
--   https://github.com/jkfarland-bot/SmallRatios/blob/7e757a973e1297239400c90182e1b507ea48b7c0/Solution.lean#L85-L87

module
public import Definitions.hex_6a.hex_6d.Def_SmallRatio
public import Definitions.hex_77.hex_d2.Def_SmallRatios_Solution
set_option autoImplicit true
@[expose] public section
public section
open SmallRatio
open Finset

theorem SmallRatio.sum_over_set {p : ℕ} (hp : p.Prime) (H : Finset (ZMod p)) :
    ∑ x ∈ H, smallRatioSum p x.val = subgroupSmallRatio p H := by sorry
