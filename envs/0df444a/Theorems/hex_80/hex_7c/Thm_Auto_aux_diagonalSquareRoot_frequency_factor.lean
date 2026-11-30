-- Prove2me | Theorems.hex_80.hex_7c.Thm_Auto_aux_diagonalSquareRoot_frequency_factor
-- name    : Auto.aux_diagonalSquareRoot_frequency_factor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:48:44.199361+00:00
-- url     : https://prove2.me/theorems/807cda08-f7f0-55d6-be34-f62c5480ff47
-- title:
--   Auto: aux diagonal Square Root frequency factor
-- statement:
--   For source label `Auto.diagonalSquareRoot` and public theorem
--   `diagonalSquareRoot_bound`, this is the frequency-side factorization with
--   `r^2 = t_1^2 - t_0^2`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7955-L7980
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7955-L7980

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

theorem Auto.aux_diagonalSquareRoot_frequency_factor {t₀ t₁ r ξ : ℝ}
    (hrsq : r ^ 2 = t₁ ^ 2 - t₀ ^ 2) :
    Real.sqrt (Auto.gaussian (t₀ * ξ) - Auto.gaussian (t₁ * ξ)) =
      Auto.gaussian ((t₀ * (Real.sqrt 2)⁻¹) * ξ) *
        Real.sqrt (1 - Auto.gaussian (r * ξ)) := by sorry
