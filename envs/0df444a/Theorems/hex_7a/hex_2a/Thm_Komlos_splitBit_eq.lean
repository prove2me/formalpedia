-- Prove2me | Theorems.hex_7a.hex_2a.Thm_Komlos_splitBit_eq
-- name    : Komlos.splitBit_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:56:20.528807+00:00
-- url     : https://prove2.me/theorems/7a2aa93f-428c-47bf-ab2a-6ad8ef942df1
-- title:
--   Komlos: split Bit eq
-- statement:
--   The Komlos construction uses the split Bit eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Split.lean#L136-L140
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Split.lean#L136-L140

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_e4.hex_f5.Def_Komlos_Split
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
variable [AddCommGroup E] [Module ℝ E]

theorem Komlos.splitBit_eq {P : E →₀ ℝ} (hP : IsDist P) (v : E) :
    splitBit v P = 2⁻¹ * (1 - shiftDist P ((2 : ℝ) • v)) := by sorry
