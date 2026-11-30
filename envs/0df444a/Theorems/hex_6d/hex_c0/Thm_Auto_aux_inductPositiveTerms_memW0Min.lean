-- Prove2me | Theorems.hex_6d.hex_c0.Thm_Auto_aux_inductPositiveTerms_memW0Min
-- name    : Auto.aux_inductPositiveTerms.memW0Min
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:29:48.964292+00:00
-- url     : https://prove2.me/theorems/6dc0959a-839b-59c1-a48b-9bc31bec9c8b
-- title:
--   aux induct Positive Terms: mem W0 Min
-- statement:
--   The aux induct Positive Terms construction uses the mem W0 Min property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L2079-L2092
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L2079-L2092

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

theorem Auto.aux_inductPositiveTerms.memW0Min {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] [MeasureSpace E] [BorelSpace E]
    {f g : E → ℝ} (hf : MemW0 f) (hg : MemW0 g) :
    MemW0 (fun x => min (f x) (g x)) := by sorry
