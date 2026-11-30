-- Prove2me | Theorems.hex_be.hex_82.Thm_Auto_aux_planeRescale_decay
-- name    : Auto.aux_planeRescale_decay
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:59:35.21925+00:00
-- url     : https://prove2.me/theorems/be828834-2b49-57d9-86b8-e5722d77366d
-- title:
--   Auto: aux plane Rescale decay
-- statement:
--   The Auto construction uses the aux plane Rescale decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4057-L4095
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L4057-L4095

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

theorem Auto.aux_planeRescale_decay (Psi : WhitneyKernelData) {t : ℝ} (ht : 0 < t)
    (v : RealPlane) :
    |aux_planeRescale t Psi.kernel v| ≤
      ∑ u : Fin 2,
        scaledBracketBumpReal (3 / 2 : ℝ) t ((W u v).1) *
          scaledBracketBumpReal (3 / 2 : ℝ) t ((W u v).2) := by sorry
