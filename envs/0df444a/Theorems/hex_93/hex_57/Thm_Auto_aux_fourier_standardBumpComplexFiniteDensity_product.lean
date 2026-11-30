-- Prove2me | Theorems.hex_93.hex_57.Thm_Auto_aux_fourier_standardBumpComplexFiniteDensity_product
-- name    : Auto.aux_fourier_standardBumpComplexFiniteDensity_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:44:58.783036+00:00
-- url     : https://prove2.me/theorems/9357c6ec-30c0-474a-8a43-047bc421f92f
-- title:
--   Auto: aux fourier standard Bump Complex Finite Density product
-- statement:
--   For `Auto.standardBumpProperties`, this is the finite
--    convolution-to-product Fourier
--   identity before evaluating the individual interval factors.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1647-L1660
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L1647-L1660

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_fourier_standardBumpComplexFiniteDensity_product (n : ℕ) (x : ℝ) :
    𝓕 (aux_standardBumpComplexFiniteDensity n) x =
      𝓕 (aux_standardBumpComplexIntervalIndicator (3 / 4)) x *
        ∏ i ∈ Finset.range n,
          𝓕 (fun t : ℝ => (2 * aux_standardBumpRadius i : ℂ)⁻¹ *
            aux_standardBumpComplexIntervalIndicator (aux_standardBumpRadius i) t) x := by sorry
