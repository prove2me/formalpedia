-- Prove2me | Theorems.hex_63.hex_6d.Thm_exists_finset_card_le_sum
-- name    : exists_finset_card_le_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:20:41.185669+00:00
-- url     : https://prove2.me/theorems/636d9d6a-7245-51d1-b577-fd44f485bde9
-- title:
--   exists finset card le sum: exists finset card le sum
-- statement:
--   Choosing at most `m` branches carrying at least `m` crossings.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5290-L5300
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5290-L5300

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex MeasureTheory
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem exists_finset_card_le_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ι → ℕ) {m : ℕ}
    (hm : m ≤ ∑ k, N k) : ∃ J : Finset ι, J.card ≤ m ∧ m ≤ ∑ k ∈ J, N k := by sorry
