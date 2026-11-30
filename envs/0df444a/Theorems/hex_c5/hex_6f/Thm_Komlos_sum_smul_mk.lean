-- Prove2me | Theorems.hex_c5.hex_6f.Thm_Komlos_sum_smul_mk
-- name    : Komlos.sum_smul_mk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:52:17.163026+00:00
-- url     : https://prove2.me/theorems/c56f3c3e-3ef0-47a5-9522-d48b42c7be7d
-- title:
--   Komlos: sum smul mk
-- statement:
--   The Komlos construction uses the sum smul mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Split.lean#L44-L48
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Split.lean#L44-L48

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_e4.hex_f5.Def_Komlos_Split
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}

theorem Komlos.sum_smul_mk [AddCommGroup E] [Module ℝ E] (A : E →₀ ℝ) (c : ℝ) :
    (A.sum fun x r ↦ r • ((x, c) : E × ℝ)) = (mean A, mass A * c) := by sorry
