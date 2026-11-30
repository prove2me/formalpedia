-- Prove2me | Theorems.hex_65.hex_d9.Thm_Monotone_finset_sum
-- name    : Monotone.finset_sum
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:10:56.331321+00:00
-- url     : https://prove2.me/theorems/65d9aa0a-2be6-5836-ad67-fc9a04ab094b
-- title:
--   Monotone: finset sum
-- statement:
--   The source theorem `Monotone.finset_sum` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Algebra.lean#L7-L11

import Mathlib.LinearAlgebra.Dimension.Finite

theorem Monotone.finset_sum {ι κ M : Type*} [Preorder ι] [AddCommMonoid M] [Preorder M]
    [AddLeftMono M] {s : Finset κ} {f : κ → ι → M} (hf : ∀ k ∈ s, Monotone (f k)) :
    Monotone fun i ↦ ∑ k ∈ s, f k i := by sorry
