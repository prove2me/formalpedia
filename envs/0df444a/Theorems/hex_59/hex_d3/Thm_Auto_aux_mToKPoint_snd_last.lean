-- Prove2me | Theorems.hex_59.hex_d3.Thm_Auto_aux_mToKPoint_snd_last
-- name    : Auto.aux_mToKPoint_snd_last
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:28:57.313862+00:00
-- url     : https://prove2.me/theorems/59d3432a-2a7e-5aaf-a82e-9a6b5b376a45
-- title:
--   Auto: aux m To KPoint snd last
-- statement:
--   Auxiliary for Proposition `Auto.cauchySchwarzKernel_memW0`, formalized as
--   `cauchySchwarzAtK_bound`.  It unfolds the final second coordinate of the
--   `mToKPoint` change of variables.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2234-L2239
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/MKernels.lean#L2234-L2239

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_mToKPoint_snd_last (d : ℕ) (z : RealVector (d + 1) × ℝ)
    (p : RealVector d) :
    (mToKPoint (d + 1) (by omega) z p).2 (Fin.last d) =
      z.2 - coordinateSum p := by sorry
