-- Prove2me | Theorems.hex_88.hex_f7.Thm_Scott1980_Neighborhood_deltaPair_fst_eq_true_iff
-- name    : Scott1980.Neighborhood.deltaPair_fst_eq_true_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:17:08.664935+00:00
-- url     : https://prove2.me/theorems/88f7c176-dd30-48c9-9e5c-c0d036db4409
-- title:
--   Neighborhood: delta Pair fst eq true iff
-- statement:
--   The Neighborhood construction uses the delta Pair fst eq true iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812d.lean#L1307-L1308
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812d.lean#L1307-L1308

import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_df.hex_1d.Def_Scott1980_Neighborhood_Exercise718
import Definitions.hex_0f.hex_17.Def_Scott1980_Neighborhood_Exercise812d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Exercise718

theorem Scott1980.Neighborhood.deltaPair_fst_eq_true_iff (k i : ℕ) : (deltaPair k i).1 = true ↔ (k / 4 ^ i) % 2 = 1 := by sorry
