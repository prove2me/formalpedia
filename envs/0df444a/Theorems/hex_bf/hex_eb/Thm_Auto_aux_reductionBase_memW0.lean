-- Prove2me | Theorems.hex_bf.hex_eb.Thm_Auto_aux_reductionBase_memW0
-- name    : Auto.aux_reductionBase_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:51.559495+00:00
-- url     : https://prove2.me/theorems/bfebb4b9-39fb-5da1-b630-99fe0452b04e
-- title:
--   Auto: aux reduction Base mem W0
-- statement:
--   The absolute reduction base kernel belongs to the Wiener space.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6092-L6106
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L6092-L6106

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

theorem Auto.aux_reductionBase_memW0 {n : ℕ} (hn : 2 ≤ n) (D : ReductionData)
    (h : ℕ) (j : ℤ) :
    MemW0 (aux_reductionBase n D h j) := by sorry
