-- Prove2me | Theorems.hex_60.hex_fc.Thm_Auto_aux_faaDiBruno_ordered_bound
-- name    : Auto.aux_faaDiBruno_ordered_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:57:46.906677+00:00
-- url     : https://prove2.me/theorems/60fc7475-f811-53ef-a784-5f662e7deb95
-- title:
--   Auto: aux faa Di Bruno ordered bound
-- statement:
--   The Auto construction uses the aux faa Di Bruno ordered bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11424-L11453
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L11424-L11453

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

theorem Auto.aux_faaDiBruno_ordered_bound
    (N : ℕ) (f g : ℝ → ℝ) (x : ℝ)
    (hg : ContDiffAt ℝ N g (f x)) (hf : ContDiffAt ℝ N f x)
    (A B : ℕ → ℝ)
    (hA : ∀ m : ℕ, m ≤ N → |iteratedDeriv m g (f x)| ≤ A m)
    (hB : ∀ m : ℕ, m ≤ N → |iteratedDeriv m f x| ≤ B m) :
    |iteratedDeriv N (g ∘ f) x| ≤
      ∑ c : OrderedFinpartition N, A c.length * ∏ j, B (c.partSize j) := by sorry
