-- Prove2me | Theorems.hex_b4.hex_7a.Thm_Auto_standardBumpFourier_integrable
-- name    : Auto.standardBumpFourier_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:53:19.583137+00:00
-- url     : https://prove2.me/theorems/b47a11f9-76e7-5105-9f1d-4af9fe67da58
-- title:
--   Auto: standard Bump Fourier integrable
-- statement:
--   The Auto construction uses the standard Bump Fourier integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L119-L124
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L119-L124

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

theorem Auto.standardBumpFourier_integrable :
    Integrable (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))) := by sorry
