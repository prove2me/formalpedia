-- Prove2me | Theorems.hex_d7.hex_54.Thm_Auto_reduction_rho_sigma_reconstruct
-- name    : Auto.reduction_rho_sigma_reconstruct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:54:03.579686+00:00
-- url     : https://prove2.me/theorems/d7540adf-936c-4e8c-a704-4d700dd88c36
-- title:
--   Auto: reduction rho sigma reconstruct
-- statement:
--   The Auto construction uses the reduction rho sigma reconstruct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L359-L383
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L359-L383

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

theorem Auto.reduction_rho_sigma_reconstruct {n : ℕ} (hn : 2 < n)
    (D : ReductionData) (h : ℕ) (j : ℤ) :
    realConvolution (rhoKernel n D.a h j) (reductionSigma D h j) =
      fun x => standardBumpRescale (rhoLowerScale D.a h j) x -
        standardBumpRescale (rhoUpperScale D.a h j) x := by sorry
