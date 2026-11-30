-- Prove2me | Theorems.hex_6a.hex_dd.Thm_Auto_aux_largeScaleSmoothing_memW0
-- name    : Auto.aux_largeScaleSmoothing_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:33:27.513853+00:00
-- url     : https://prove2.me/theorems/6add4e78-00e5-5efc-afe8-f292c3a1cff3
-- title:
--   Auto: aux large Scale Smoothing mem W0
-- statement:
--   The Auto construction uses the aux large Scale Smoothing mem W0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1393-L1402
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1393-L1402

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

theorem Auto.aux_largeScaleSmoothing_memW0 (M : RealPlane → ℝ) (hM : MemW0 M)
    {t : ℝ} (ht : 0 < t) : MemW0 (aux_largeScaleSmoothing M t) := by sorry
