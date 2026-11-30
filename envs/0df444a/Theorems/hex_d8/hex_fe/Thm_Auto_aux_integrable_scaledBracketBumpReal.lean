-- Prove2me | Theorems.hex_d8.hex_fe.Thm_Auto_aux_integrable_scaledBracketBumpReal
-- name    : Auto.aux_integrable_scaledBracketBumpReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:49:49.135882+00:00
-- url     : https://prove2.me/theorems/d8fe98f3-e3ce-5012-8678-d49f527678e2
-- title:
--   Auto: aux integrable scaled Bracket Bump Real
-- statement:
--   For source label `Auto.twoBumpEstimate` and public theorem
--    `twoBumpEstimate`, this
--   establishes integrability of a scaled bracket profile.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6766-L6772
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6766-L6772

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

theorem Auto.aux_integrable_scaledBracketBumpReal (n s : ℝ) (hn : 1 < n) (hs : 0 < s) :
    Integrable (fun x : ℝ => scaledBracketBumpReal n s x) := by sorry
