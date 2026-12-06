-- Prove2me | Theorems.hex_b2.hex_dd.Thm_PvsNP_weighted_head_graph_eq_singleton
-- name    : PvsNP.weighted_head_graph_eq_singleton
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T20:25:16.487346+00:00
-- url     : https://prove2.me/theorems/b2dd5593-a9a9-5b76-8ddd-990895d0f9c0
-- title:
--   Weighted graph residuals certify a singleton address
-- statement:
--   For a finite address set over any field, a weight row is a singleton indicator and acts on a value row by evaluating at that address if and only if the Boolean residuals and off-diagonal products vanish and its total weight is one. The statement also holds in finite characteristic.
-- source:
--   Native multitape Turing machine trace verification

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

open Function Turing.MultiTapeTM.Universal
set_option autoImplicit false

theorem PvsNP.weighted_head_graph_eq_singleton {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] (weight : ι → F) :
    (∃ head : ι, (∀ a, weight a = if a = head then 1 else 0) ∧
      ∀ value : ι → F, (∑ a, weight a * value a) = value head) ↔
    (∀ a, weight a * (weight a - 1) = 0) ∧
    (∀ a b, a ≠ b → weight a * weight b = 0) ∧ ∑ a, weight a = 1 := by sorry
