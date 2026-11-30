-- Prove2me | Theorems.hex_c5.hex_62.Thm_NUS_exists_departing_pair
-- name    : NUS.exists_departing_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:21:50.985943+00:00
-- url     : https://prove2.me/theorems/c562949e-788c-538d-99e6-84291ed6a0f7
-- title:
--   NUS: exists departing pair
-- statement:
--   Two light blocks have a collision row which leaves their rectangle.  This is the
--   precise contrapositive of the clean-rectangle lemma used at the start of every round.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L64-L75
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L64-L75

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.exists_departing_pair {p n : ℕ} [Fact p.Prime] (S : MinimalNUS p n)
    (P : S.Pairing) (X Y : Finset (Fin n)) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hXY : Disjoint X Y) (hlight : 2 ^ (X.card + Y.card - 2) < p) :
    ∃ t ∈ MinimalNUS.rectangle X Y, P.μ t ∉ MinimalNUS.rectangle X Y := by sorry
