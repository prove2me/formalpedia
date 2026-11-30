-- Prove2me | Theorems.hex_92.hex_05.Thm_Auto_aux_formPosFiber_add_coordinateSum
-- name    : Auto.aux_formPosFiber_add_coordinateSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:14:05.577156+00:00
-- url     : https://prove2.me/theorems/92052cdf-9e56-5ecb-b93e-27540ca48b37
-- title:
--   Auto: aux form Pos Fiber add coordinate Sum
-- statement:
--   The Auto construction uses the aux form Pos Fiber add coordinate Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L791-L804
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/Miscellany.lean#L791-L804

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_formPosFiber_add_coordinateSum (d : ℕ)
    (F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ)
    (x : RealVector (d + 1)) (r : ℝ) :
    aux_formPosFiber d F x (r + Auto.coordinateSum x) =
      ∏ i : Fin (d + 1),
        F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i)
          (concatVector (d + 1) 1 (by omega) (fun _ : Fin 1 => r)
            (eraseVector i x)) := by sorry
