-- Prove2me | Theorems.hex_a0.hex_66.Thm_Auto_aux_secondGaussianS_bound
-- name    : Auto.aux_secondGaussianS_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:54:10.672294+00:00
-- url     : https://prove2.me/theorems/a0660e3d-1bbe-58a1-af07-1b41498714d6
-- title:
--   Auto: aux second Gaussian S bound
-- statement:
--   For `Auto.secondGaussianEstimate`, Faa di Bruno gives the
--    quadratic-tail bound for
--   the singular factor.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13070-L13085
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13070-L13085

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

theorem Auto.aux_secondGaussianS_bound (k : ℕ) (t nu xi : ℝ)
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0) (ht : Real.sqrt 3 / 2 ≤ t)
    (hxi : 1 / 2 ≤ |xi|) :
    ‖iteratedDeriv k (aux_secondGaussianS t nu) xi‖ ≤
      C_faaDiBruno k * |xi|⁻¹ ^ 2 := by sorry
