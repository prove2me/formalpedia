-- Prove2me | Theorems.hex_5c.hex_d5.Thm_Auto_aux_intervalDifferenceQuotient_lipschitz
-- name    : Auto.aux_intervalDifferenceQuotient_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:36:35.872051+00:00
-- url     : https://prove2.me/theorems/5cd5336a-6b5e-5bc1-9b27-5e9effcb648a
-- title:
--   Auto: aux interval Difference Quotient lipschitz
-- statement:
--   For `Auto.standardBumpProperties`, this auxiliary propagates a
--    Lipschitz bound through
--   the symmetric interval difference quotient, producing the next reciprocal-radius factor.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L981-L1005
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L981-L1005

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

theorem Auto.aux_intervalDifferenceQuotient_lipschitz (f : ℝ → ℝ) (L r x y : ℝ)
    (hr : 0 < r) (hLip : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|) :
    |((f (x + r) - f (x - r)) / (2 * r)) -
      ((f (y + r) - f (y - r)) / (2 * r))| ≤ (L / r) * |x - y| := by sorry
