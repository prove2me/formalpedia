-- Prove2me | Theorems.hex_51.hex_d2.Thm_Auto_aux_standardBump_leibniz_exponent
-- name    : Auto.aux_standardBump_leibniz_exponent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:47:04.348822+00:00
-- url     : https://prove2.me/theorems/51d213b9-5109-4578-a569-222928713043
-- title:
--   Auto: aux standard Bump leibniz exponent
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_fourierDerivativeEstimate`, this is the exponent ledger for one
--   Leibniz summand in every order at least three.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4136-L4150
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4136-L4150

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

theorem Auto.aux_standardBump_leibniz_exponent (m N i : ℕ) (hN : 3 ≤ N) (hi : i ≤ N) :
    N + (4 * m + i ^ 2) +
      ((N - i) * (N - i + 1) / 2 + 5 * (N - i) + 6) ≤
      4 * m + 2 * N ^ 2 + 4 * N := by sorry
