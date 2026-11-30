-- Prove2me | Theorems.hex_81.hex_aa.Thm_Auto_aux_memW0_add
-- name    : Auto.aux_memW0_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:30:11.408753+00:00
-- url     : https://prove2.me/theorems/81aa0b58-6360-5996-bc6c-97111eec802e
-- title:
--   Auto: aux mem W0 add
-- statement:
--   Auxiliary closure of `W₀` under addition.  This is used for the finite sums
--   over the manuscript's kernel index sets.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L569-L593
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L569-L593

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section

theorem Auto.aux_memW0_add {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasureSpace E] [BorelSpace E] {f g : E → ℝ} (hf : MemW0 f) (hg : MemW0 g) :
    MemW0 (fun x => f x + g x) := by sorry
