-- Prove2me | Theorems.hex_55.hex_8e.Thm_Auto_aux_whitney_residue_mod
-- name    : Auto.aux_whitney_residue_mod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:01:32.023044+00:00
-- url     : https://prove2.me/theorems/558e8f60-a23b-411b-8f58-4393723bfcda
-- title:
--   Auto: aux whitney residue mod
-- statement:
--   The Auto construction uses the aux whitney residue mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5561-L5565
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5561-L5565

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.aux_whitney_residue_mod (s : Fin 11) (q : ℕ) :
    (⟨(11 * q + s.1) % 11, Nat.mod_lt _ (by omega)⟩ : Fin 11) = s := by sorry
