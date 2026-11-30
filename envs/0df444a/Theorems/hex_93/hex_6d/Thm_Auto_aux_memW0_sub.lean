-- Prove2me | Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub
-- name    : Auto.aux_memW0_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:35:39.599946+00:00
-- url     : https://prove2.me/theorems/936d3b96-00d7-507a-b4e9-f784c9b18a6f
-- title:
--   Auto: aux mem W0 sub
-- statement:
--   Auxiliary for Proposition `Auto.monotonicityK`, formalized as
--   `monotonicityK`.
--   It forms the `W₀` difference to which positivity is applied.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9926-L9930
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L9926-L9930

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

theorem Auto.aux_memW0_sub {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasureSpace E] [BorelSpace E] {f g : E → ℝ} (hf : MemW0 f) (hg : MemW0 g) :
    MemW0 (fun x => f x - g x) := by sorry
