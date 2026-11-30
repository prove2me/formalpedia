-- Prove2me | Theorems.hex_64.hex_b1.Thm_Auto_aux_memW0_abs
-- name    : Auto.aux_memW0_abs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:43:43.927337+00:00
-- url     : https://prove2.me/theorems/64b1aa6c-e350-5362-8a69-3149fe98ff77
-- title:
--   Auto: aux mem W0 abs
-- statement:
--   Auxiliary closure of `W₀` under the absolute value.  It is used to form the
--   positive measures occurring in the Cauchy--Schwarz steps without changing the
--   local Wiener envelope.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L555-L563
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/KKernels.lean#L555-L563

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

theorem Auto.aux_memW0_abs {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasureSpace E] [BorelSpace E] {f : E → ℝ} (hf : MemW0 f) :
    MemW0 (fun x => |f x|) := by sorry
