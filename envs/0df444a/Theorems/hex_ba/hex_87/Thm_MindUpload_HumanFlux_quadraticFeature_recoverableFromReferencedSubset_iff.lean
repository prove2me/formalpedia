-- Prove2me | Theorems.hex_ba.hex_87.Thm_MindUpload_HumanFlux_quadraticFeature_recoverableFromReferencedSubset_iff
-- name    : MindUpload.HumanFlux.quadraticFeature_recoverableFromReferencedSubset_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-04T19:05:27.49235+00:00
-- url     : https://prove2.me/theorems/ba87329b-1fe8-5709-a0f4-79a3db05ce7e
-- title:
--   Exactly which quadratic EEG features survive a common reference and missing channels?
-- statement:
--   Consider a finite set of channels $I$ and a recorded subset $O$. At one time point, a potential vector $x$ is observed on $O$ only after subtracting an unknown common reference. Thus two vectors $x,y$ are indistinguishable if $x_i-y_i$ is constant for $i\in O$. For a fixed real symmetric coefficient matrix $C$, consider the quadratic spatial feature
--   $$Q(x)=\sum_{i,j} C_{ij}x_ix_j.$$
--   Prove that all indistinguishable vectors have the same $Q$ if and only if each row sum of $C$ is zero and every column for a missing channel is identically zero. The theorem accounts for both reference ambiguity and omitted channels; it makes no claim about real EEG acquisition noise or a particular frequency-estimation method.
-- source:
--   https://mind-upload.com/projects/resources/

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace MindUpload.HumanFlux

theorem quadraticFeature_recoverableFromReferencedSubset_iff
    {I : Type*} [Fintype I] [DecidableEq I]
    (O : Finset I) (c : I → I → ℝ) (symm : ∀ i j, c i j = c j i) :
    let Q := fun x : I → ℝ => ∑ i, ∑ j, c i j * x i * x j
    (∀ x y : I → ℝ, (∃ r : ℝ, ∀ i ∈ O, x i - y i = r) → Q x = Q y) ↔
    (∀ i, (∑ j, c i j) = 0) ∧ (∀ j, j ∉ O → ∀ i, c i j = 0) := by sorry
end MindUpload.HumanFlux
