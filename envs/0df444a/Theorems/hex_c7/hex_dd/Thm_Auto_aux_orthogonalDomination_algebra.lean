-- Prove2me | Theorems.hex_c7.hex_dd.Thm_Auto_aux_orthogonalDomination_algebra
-- name    : Auto.aux_orthogonalDomination_algebra
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:48:29.811026+00:00
-- url     : https://prove2.me/theorems/c7dd7b60-1f35-56d5-97ac-8acaba9f7009
-- title:
--   Auto: aux orthogonal Domination algebra
-- statement:
--   Source label `Auto.orthogonalDomination`; auxiliary for
--    `orthogonalDomination`, combining
--   the two coordinate estimates into the stated alternative.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7182-L7226
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L7182-L7226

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

theorem Auto.aux_orthogonalDomination_algebra (s c A B P Q : ℝ)
    (hs : 0 < s) (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hsq : s ^ 2 + c ^ 2 = 1)
    (hfirst : P * s ≤ B + A * c)
    (hsecond : Q ≤ s * A + c * P) :
    P ≤ 2 * s⁻¹ * B ∨ Q ≤ 2 * s⁻¹ * A := by sorry
