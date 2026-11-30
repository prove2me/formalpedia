-- Prove2me | Theorems.hex_b5.hex_f5.Thm_Auto_aux_caseTwo_scratch_nMultiplierRho_negative_decay_bound_collapsed
-- name    : Auto.aux_caseTwo.scratch_nMultiplierRho_negative_decay_bound_collapsed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:11:53.46523+00:00
-- url     : https://prove2.me/theorems/b5f54cad-6bd1-5e39-8147-096ba506b465
-- title:
--   aux case Two: scratch n Multiplier Rho negative decay bound collapsed
-- statement:
--   The aux case Two construction uses the scratch n Multiplier Rho negative decay bound collapsed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8931-L8988
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8931-L8988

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

theorem Auto.aux_caseTwo.scratch_nMultiplierRho_negative_decay_bound_collapsed {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hzero : ι.1.1 ≠ 0) (hnegative : ι.1.1 < 0)
    (x : ℝ) :
    |nMultiplierRho γ hkn ι i j x| ≤
      3 * C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
        scaledBracketBump 3
          ((2 : ℝ) ^ (ι.1.1 + 1) * γ.scales i 1
            (j - (geometricDelta γ : ℤ) - 1)) x := by sorry
