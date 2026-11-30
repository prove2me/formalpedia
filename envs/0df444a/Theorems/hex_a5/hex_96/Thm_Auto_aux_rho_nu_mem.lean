-- Prove2me | Theorems.hex_a5.hex_96.Thm_Auto_aux_rho_nu_mem
-- name    : Auto.aux_rho_nu_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:44:08.625131+00:00
-- url     : https://prove2.me/theorems/a5967655-d12d-4706-aa8b-75facc1bee6d
-- title:
--   Auto: aux rho nu mem
-- statement:
--   The Auto construction uses the aux rho nu mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L119-L122
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L119-L122

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_rho_nu_mem {n : ℕ} (_hn : 2 ≤ n) :
    aux_reductionNu n ∈ Set.Ico (-1 : ℝ) 0 := by sorry
