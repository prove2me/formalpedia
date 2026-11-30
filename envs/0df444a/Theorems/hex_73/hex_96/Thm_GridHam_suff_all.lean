-- Prove2me | Theorems.hex_73.hex_96.Thm_GridHam_suff_all
-- name    : GridHam.suff_all
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T22:16:22.999731+00:00
-- url     : https://prove2.me/theorems/7396e237-77fe-4247-ace8-fd3e63eff5ec
-- title:
--   Grid Ham: suff all
-- statement:
--   The Grid Ham construction uses the suff all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zzyzek/GridHam2D-Lean/blob/45eec4d0c85c2d5b6d44a6bf032b2092536cecac/GridHam/Main.lean#L146-L151
-- source:
--   https://github.com/zzyzek/GridHam2D-Lean/blob/45eec4d0c85c2d5b6d44a6bf032b2092536cecac/GridHam/Main.lean#L146-L151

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

theorem GridHam.suff_all : ∀ n, SuffP n
  := by sorry
