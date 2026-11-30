-- Prove2me | Theorems.hex_9a.hex_ed.Thm_Auto_aux_planeRescale_memW0
-- name    : Auto.aux_planeRescale_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:26:54.667252+00:00
-- url     : https://prove2.me/theorems/9aedb9de-22bc-4554-b6ef-8108929d7183
-- title:
--   Auto: aux plane Rescale mem W0
-- statement:
--   The Auto construction uses the aux plane Rescale mem W0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3916-L3926
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L3916-L3926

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

theorem Auto.aux_planeRescale_memW0 (Psi : RealPlane → ℝ) (hPsi : MemW0 Psi)
    {t : ℝ} (ht : 0 < t) : MemW0 (aux_planeRescale t Psi) := by sorry
