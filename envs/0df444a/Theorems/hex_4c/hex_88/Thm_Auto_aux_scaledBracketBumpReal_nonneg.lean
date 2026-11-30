-- Prove2me | Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg
-- name    : Auto.aux_scaledBracketBumpReal_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:28:58.311736+00:00
-- url     : https://prove2.me/theorems/4c88cb69-3ace-5bdf-963e-e52afa7dc4ee
-- title:
--   Auto: aux scaled Bracket Bump Real nonneg
-- statement:
--   For source label `Auto.twoBumpEstimate` and public theorem
--    `twoBumpEstimate`, this
--   records nonnegativity of scaled bracket profiles.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6904-L6907
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L6904-L6907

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

theorem Auto.aux_scaledBracketBumpReal_nonneg (n s x : ℝ) (hs : 0 < s) :
    0 ≤ scaledBracketBumpReal n s x := by sorry
