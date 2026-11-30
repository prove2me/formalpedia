-- Prove2me | Theorems.hex_d4.hex_59.Thm_Auto_aux_secondGaussian_leibniz_majorant
-- name    : Auto.aux_secondGaussian_leibniz_majorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:54:27.289098+00:00
-- url     : https://prove2.me/theorems/d459eb28-b8c2-4ba7-b40f-0e3f544c964b
-- title:
--   Auto: aux second Gaussian leibniz majorant
-- statement:
--   For `Auto.secondGaussianEstimate`, this is the
--    complex-valued Leibniz estimate used
--   to combine the Gaussian-bump and Faa di Bruno bounds.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13210-L13244
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L13210-L13244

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

theorem Auto.aux_secondGaussian_leibniz_majorant (N : ℕ) (Q S : ℝ → ℂ) (x T : ℝ)
    (A B : ℕ → ℝ) (hQcont : ContDiffAt ℝ N Q x)
    (hScont : ContDiffAt ℝ N S x) (_hT : 0 ≤ T)
    (hA : ∀ l : ℕ, l ≤ N → 0 ≤ A l)
    (hB : ∀ l : ℕ, l ≤ N → 0 ≤ B l)
    (hQ : ∀ l : ℕ, l ≤ N → ‖iteratedDeriv l Q x‖ ≤ A l)
    (hS : ∀ l : ℕ, l ≤ N → ‖iteratedDeriv l S x‖ ≤ B l * T) :
    ‖iteratedDeriv N (Q * S) x‖ ≤
      ∑ l ∈ Finset.range (N + 1), (Nat.choose N l : ℝ) * A l * B (N - l) * T := by sorry
