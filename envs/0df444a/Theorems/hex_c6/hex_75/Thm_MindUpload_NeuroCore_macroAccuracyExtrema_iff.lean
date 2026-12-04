-- Prove2me | Theorems.hex_c6.hex_75.Thm_MindUpload_NeuroCore_macroAccuracyExtrema_iff
-- name    : MindUpload.NeuroCore.macroAccuracyExtrema_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-04T12:43:01.55226+00:00
-- url     : https://prove2.me/theorems/c6757447-5d21-5259-9359-39b782785a0f
-- title:
--   Sharp bounds on participant-balanced EEG accuracy from pooled successes
-- statement:
--   Consider an EEG evaluation restricted to previously unseen participants who have at least one accepted decision. Participant $i$ has $c_i$ accepted decisions, but only the pooled total $K$ of correct decisions is known. A compatible completion assigns $x_i$ correct decisions with $0\le x_i\le c_i$ and $\sum_i x_i=K$. The participant-balanced accuracy is the average of $x_i/c_i$. Multiply by a common denominator (and omit the fixed participant count) to obtain the integer objective
--   $$S(x)=\sum_i w_i x_i, \qquad w_i=D/c_i,$$
--   where $D$ is a positive common multiple of the $c_i$. For general integer weights, prove that a compatible allocation maximizes $S$ if and only if $w_i\ge w_j$ whenever $x_i>0$ and $x_j<c_j$. Prove also that it minimizes $S$ if and only if the same condition holds with the inequality reversed. Thus the upper bound allocates successes to people with fewer accepted decisions first, and the lower bound does the opposite. This bounds a reporting ambiguity, not generalization to a new cohort; participants with zero accepted decisions need separate coverage reporting.
-- source:
--   https://mind-upload.com/projects/neurocore/

import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace MindUpload.NeuroCore

theorem macroAccuracyExtrema_iff
    {I : Type*} [Fintype I] [DecidableEq I]
    (c w x : I → ℤ) (hx0 : ∀ i, 0 ≤ x i) (hxc : ∀ i, x i ≤ c i) :
    ((∀ y : I → ℤ, (∀ i, 0 ≤ y i) → (∀ i, y i ≤ c i) →
       (∑ i, y i) = (∑ i, x i) →
       (∑ i, w i * y i) ≤ (∑ i, w i * x i)) ↔
    (∀ i j, 0 < x i → x j < c j → w j ≤ w i)) ∧
    ((∀ y : I → ℤ, (∀ i, 0 ≤ y i) → (∀ i, y i ≤ c i) →
       (∑ i, y i) = (∑ i, x i) →
       (∑ i, w i * x i) ≤ (∑ i, w i * y i)) ↔
    (∀ i j, 0 < x i → x j < c j → w i ≤ w j)) := by sorry
end MindUpload.NeuroCore
