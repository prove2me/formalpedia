-- Prove2me | Theorems.hex_a2.hex_cb.Thm_GridHam_step_normalized
-- name    : GridHam.step_normalized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T22:16:10.388436+00:00
-- url     : https://prove2.me/theorems/a2cb03c3-6ae5-4b7b-9271-4d0d3ea39452
-- title:
--   Grid Ham: step normalized
-- statement:
--   **Induction step, normalized case** (`h ≤ w`, `s.x ≤ t.x`).
--
--   Source: https://github.com/zzyzek/GridHam2D-Lean/blob/45eec4d0c85c2d5b6d44a6bf032b2092536cecac/GridHam/Main.lean#L56-L116
-- source:
--   https://github.com/zzyzek/GridHam2D-Lean/blob/45eec4d0c85c2d5b6d44a6bf032b2092536cecac/GridHam/Main.lean#L56-L116

module
public import Definitions.hex_93.hex_cd.Def_GridHam_PrimeTable
public import Definitions.hex_39.hex_16.Def_GridHam_Arith
public import Definitions.hex_2e.hex_53.Def_GridHam_StripSplit
public import Definitions.hex_ef.hex_38.Def_GridHam_Reduction
public import Definitions.hex_82.hex_b1.Def_GridHam_Necessity
public import Definitions.hex_bf.hex_6a.Def_GridHam_Main
set_option autoImplicit true
@[expose] public section
public section
open GridHam

theorem GridHam.step_normalized (n : ℕ) (IH : SuffP n) (w h : ℕ) (s t : Coord)
    (hsz : w + h ≤ n + 1) (hwh : h ≤ w) (hle : s.1 ≤ t.1)
    (hs : InBounds w h s) (ht : InBounds w h t) (hst : s ≠ t)
    (hacc : IsAcceptable w h s t) : HasHamPath w h s t := by sorry
