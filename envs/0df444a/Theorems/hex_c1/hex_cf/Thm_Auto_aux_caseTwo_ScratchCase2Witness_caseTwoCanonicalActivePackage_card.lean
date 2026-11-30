-- Prove2me | Theorems.hex_c1.hex_cf.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwoCanonicalActivePackage_card
-- name    : Auto.aux_caseTwo.ScratchCase2Witness.caseTwoCanonicalActivePackage_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:28:03.756793+00:00
-- url     : https://prove2.me/theorems/c1cffe01-b129-5fdf-abea-4429fda4bdfb
-- title:
--   Scratch Case2 Witness: case Two Canonical Active Package card
-- statement:
--   The manuscript's `14` count applies only when the H package has its two orientation-one
--   entries.  In the other canonical orientation all six occurrences are orientation zero, so the
--   same construction has exactly `18` unpadded outputs.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10458-L10464
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10458-L10464

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Witness

theorem Auto.aux_caseTwo.ScratchCase2Witness.caseTwoCanonicalActivePackage_card {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (lam : ℤ → ℝ) :
    (caseTwoActivePackage lam (aux_hKernelGaussianMultiset γ i)).card =
      if γ.orientation i = 0 then 18 else 14 := by sorry
