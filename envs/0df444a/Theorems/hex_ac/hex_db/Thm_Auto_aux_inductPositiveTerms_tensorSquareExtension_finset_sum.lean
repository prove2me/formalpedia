-- Prove2me | Theorems.hex_ac.hex_db.Thm_Auto_aux_inductPositiveTerms_tensorSquareExtension_finset_sum
-- name    : Auto.aux_inductPositiveTerms.tensorSquareExtension_finset_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:42:19.844256+00:00
-- url     : https://prove2.me/theorems/acdb40b1-77dd-4368-9a1e-fbb5f7445755
-- title:
--   aux induct Positive Terms: tensor Square Extension finset sum
-- statement:
--   The aux induct Positive Terms construction uses the tensor Square Extension finset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1956-L1965
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L1956-L1965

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

theorem Auto.aux_inductPositiveTerms.tensorSquareExtension_finset_sum {k : ℕ}
    {α : Type*} (s : Finset α) (G : α → ℤ → MKernel k)
    (phi : ℤ → ℝ → ℝ) (j : ℤ) :
    tensorSquareExtension (k + 1) (by omega) (Fin.last k)
      (fun x => ∑ r ∈ s, G r j x) (phi j) =
      fun y => ∑ r ∈ s,
        tensorSquareExtension (k + 1) (by omega) (Fin.last k) (G r j) (phi j) y := by sorry
