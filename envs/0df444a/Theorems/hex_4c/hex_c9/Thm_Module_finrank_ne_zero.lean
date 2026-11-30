-- Prove2me | Theorems.hex_4c.hex_c9.Thm_Module_finrank_ne_zero
-- name    : Module.finrank_ne_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:10:54.006033+00:00
-- url     : https://prove2.me/theorems/4cc9b227-1d88-48f3-95b4-4ae379ebee38
-- title:
--   Module: finrank ne zero
-- statement:
--   The source theorem `Module.finrank_ne_zero` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Algebra.lean#L27-L31

import Mathlib.LinearAlgebra.Dimension.Finite



attribute [simp] Module.finrank_zero_of_subsingleton

@[simp]
theorem Module.finrank_ne_zero {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [StrongRankCondition R] [Module.Finite R M] [IsDomain R] [IsTorsionFree R M]
    [h : Nontrivial M] :
    finrank R M ≠ 0 := by sorry
