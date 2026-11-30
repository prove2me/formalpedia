-- Prove2me | Theorems.hex_74.hex_19.Thm_Komlos_sum_smul_inl
-- name    : Komlos.sum_smul_inl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:54:28.708083+00:00
-- url     : https://prove2.me/theorems/7419236d-d651-4764-8822-54d98baf4e80
-- title:
--   Komlos: sum smul inl
-- statement:
--   The Komlos construction uses the sum smul inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Split.lean#L50-L53
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Split.lean#L50-L53

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_e4.hex_f5.Def_Komlos_Split
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}

theorem Komlos.sum_smul_inl [AddCommGroup E] [Module ℝ E] {ι : Type*} (s : Finset ι) (ε : ι → ℝ)
    (v : ι → E) : ∑ i ∈ s, ε i • ((v i, 0) : E × ℝ) = (∑ i ∈ s, ε i • v i, 0) := by sorry
