-- Prove2me | Theorems.hex_c5.hex_69.Thm_Komlos_mass_smul
-- name    : Komlos.mass_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:37:45.296484+00:00
-- url     : https://prove2.me/theorems/c569aadb-ede4-4152-9de2-a89a4dca101d
-- title:
--   Komlos: mass smul
-- statement:
--   The Komlos construction uses the mass smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Distribution.lean#L49-L50
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Distribution.lean#L49-L50

module
public import Mathlib
public import Definitions.hex_a6.hex_4b.Def_Komlos_Distribution
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}

theorem Komlos.mass_smul (c : ℝ) (P : E →₀ ℝ) : mass (c • P) = c * mass P := by sorry
