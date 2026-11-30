-- Prove2me | Theorems.hex_9e.hex_a6.Thm_Auto_aux_inductPositiveTerms_memW0ConstMulNonneg
-- name    : Auto.aux_inductPositiveTerms.memW0ConstMulNonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:19:55.655376+00:00
-- url     : https://prove2.me/theorems/9ea68522-2694-52f9-a13b-536f96b86f82
-- title:
--   aux induct Positive Terms: mem W0 Const Mul Nonneg
-- statement:
--   The aux induct Positive Terms construction uses the mem W0 Const Mul Nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1292-L1310
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1292-L1310

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
open Auto.aux_inductPositiveTerms

theorem Auto.aux_inductPositiveTerms.memW0ConstMulNonneg {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [MeasureSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : MemW0 f) (c : ℝ) (hc : 0 ≤ c) :
    MemW0 (fun x => c * f x) := by sorry
