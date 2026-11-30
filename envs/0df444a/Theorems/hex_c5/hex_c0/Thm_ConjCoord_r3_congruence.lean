-- Prove2me | Theorems.hex_c5.hex_c0.Thm_ConjCoord_r3_congruence
-- name    : ConjCoord.r3_congruence
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T20:03:16.630002+00:00
-- url     : https://prove2.me/theorems/c5c08c48-0617-5364-8eb5-f6536e636a7e
-- title:
--   Conj Coord: r3 congruence
-- statement:
--   The congruence for sums of three squares: `r₃(2p) - r₃(p) ≡ 96 A (mod 192)`.
--
--   Source: https://github.com/jkfarland-bot/ConjCoord/blob/c956f4808ba6c6f15a1d4234a04cd8fc56be2711/Solution.lean#L85-L88
-- source:
--   https://github.com/jkfarland-bot/ConjCoord/blob/c956f4808ba6c6f15a1d4234a04cd8fc56be2711/Solution.lean#L85-L88

module
public import Definitions.hex_78.hex_f4.Def_ConjCoord
public import Definitions.hex_13.hex_fd.Def_ConjCoord_Solution
public import Theorems.hex_4c.hex_f2.Thm_ConjCoord_Proof_r3_congruence

set_option autoImplicit true
@[expose] public section
public section
open Finset
open ConjCoord

theorem ConjCoord.r3_congruence (S : SturmInput phi 512) {p : ℕ} (hp : p.Prime) (h5 : p % 16 = 5)
    {a b : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hb : Even b) :
    (r3 (2 * p) : ℤ) - r3 p ≡ 96 * octA b [ZMOD 192] := by sorry
