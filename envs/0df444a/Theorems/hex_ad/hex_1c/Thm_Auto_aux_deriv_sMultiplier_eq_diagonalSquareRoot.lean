-- Prove2me | Theorems.hex_ad.hex_1c.Thm_Auto_aux_deriv_sMultiplier_eq_diagonalSquareRoot
-- name    : Auto.aux_deriv_sMultiplier_eq_diagonalSquareRoot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:43:48.533981+00:00
-- url     : https://prove2.me/theorems/ad1c69ed-14c0-5784-ad08-89c8332c04f0
-- title:
--   Auto: aux deriv s Multiplier eq diagonal Square Root
-- statement:
--   This auxiliary derivative identity transfers the preliminary derivative estimate for the
--   diagonal-square-root kernel to the raw `sMultiplier` definition.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L927-L939
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L927-L939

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

theorem Auto.aux_deriv_sMultiplier_eq_diagonalSquareRoot {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) (x : ℝ) :
    deriv (sMultiplier γ i j) x =
      deriv (diagonalSquareRoot (aux_sMultiplierScale γ i (j - 1))
        (aux_sMultiplierScale γ i j)) x := by sorry
