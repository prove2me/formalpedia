-- Prove2me | Theorems.hex_a9.hex_1d.Thm_Combinatorics_ArithmeticProgression_card_grids_le
-- name    : Combinatorics.ArithmeticProgression.card_grids_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:02:39.144529+00:00
-- url     : https://prove2.me/theorems/a91df869-14c4-46e8-8640-8339fe9ba70f
-- title:
--   Arithmetic Progression: card grids le
-- statement:
--   The Arithmetic Progression construction uses the card grids le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Varnavides.lean#L55-L58
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Varnavides.lean#L55-L58

module
public import Definitions.hex_f2.hex_65.Def_DensityHalesJewett_Szemeredi
public import Definitions.hex_c0.hex_3f.Def_DensityHalesJewett_Varnavides
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics Combinatorics.ArithmeticProgression

theorem Combinatorics.ArithmeticProgression.card_grids_le (m n D : ℕ) :
    #(grids m n D) ≤ n * D := by sorry
