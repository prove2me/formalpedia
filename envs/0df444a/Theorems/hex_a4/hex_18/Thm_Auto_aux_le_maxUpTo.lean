-- Prove2me | Theorems.hex_a4.hex_18.Thm_Auto_aux_le_maxUpTo
-- name    : Auto.aux_le_maxUpTo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:44:18.350253+00:00
-- url     : https://prove2.me/theorems/a418439f-9f52-572e-b183-112dd912e8c9
-- title:
--   Auto: aux le max Up To
-- statement:
--   For `Auto.meanValueBumpEstimate`, `aux_maxUpTo` bounds each of
--    the finitely many
--   derivative profiles used by the public theorem `meanValueBumpEstimate`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4792-L4796
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L4792-L4796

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

theorem Auto.aux_le_maxUpTo (f : ℕ → ℝ) {nu N : ℕ} (hnu : nu ≤ N) :
    f nu ≤ aux_maxUpTo f N := by sorry
