-- Prove2me | Theorems.hex_80.hex_2f.Thm_MindUpload_BoxRandomization_exactRandomizationTailExtremaOnOutcomeBox
-- name    : MindUpload.BoxRandomization.exactRandomizationTailExtremaOnOutcomeBox
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-15T02:34:58.436531+00:00
-- url     : https://prove2.me/theorems/802f5f49-afd0-5c57-b57f-4a45c61e8061
-- title:
--   Exact randomization p-value extremes with interval-bounded intervention outcomes
-- statement:
--   The validation guide recommends fixing the inference rule before evaluating responses to held-out interventions. Consider a one-sided, finite randomization test for a response measured under a prespecified intervention. The observed treated set is T. The randomization design has a finite collection Ω of possible treated sets of the same size as T and a nonnegative weight w(S) for each S in Ω. In a test of a sharp no-effect null, treat the outcome vector y as fixed while assignments vary. Count ties in the upper tail. Missing or rounded outcomes are represented by integer intervals $[l_i,u_i]$ whose Cartesian product is the feasible outcome set, fixed before inspecting the test result. The unnormalized upper-tail mass is the total weight of assignments S for which the treated sum under S is at least that under T. Writing $M(y)$ for the mass, this is
--   $$M(y)=\sum_{S\in\Omega} w(S)\,\mathbf{1}\!\left\{\sum_{i\in S\setminus T}y_i\ge\sum_{i\in T\setminus S}y_i\right\}.$$ Dividing by the fixed total weight, when positive, gives the tail probability.
--
--   Prove that the smallest possible mass over the entire outcome box is attained by setting units in T to their upper endpoints and all other units to their lower endpoints. Prove that the largest possible mass is attained at the opposite corner. Both corners are feasible, so these bounds are exact. For example, under complete randomization of two treated units among four, let T be the first two units and let the outcomes be an unknown integer between 0 and 5, then 3, 2 and 2. The exact upper-tail probabilities at the two extreme corners are 1/6 and 4/6.
--
--   This gives a sensitivity check conditional on a known assignment design and independently feasible outcome bounds. It does not justify the sharp null, impute outcomes, or provide exact extrema when feasible outcomes must also satisfy shared constraints.
-- source:
--   https://mind-upload.com/validation.html

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.SDiff

open scoped BigOperators

theorem MindUpload.BoxRandomization.exactRandomizationTailExtremaOnOutcomeBox
    {I : Type} [DecidableEq I] (T : Finset I)
    (Ω : Finset (Finset I)) (w : Finset I → ℕ) (lo hi : I → ℤ)
    (h : ∀ i, lo i ≤ hi i) :
    let feasible := fun y : I → ℤ => ∀ i, lo i ≤ y i ∧ y i ≤ hi i
    let low : I → ℤ := fun i => if i ∈ T then hi i else lo i
    let high : I → ℤ := fun i => if i ∈ T then lo i else hi i
    let mass : (I → ℤ) → ℕ := fun y =>
      ∑ S ∈ Ω, if (∑ i ∈ T \ S, y i) ≤ (∑ i ∈ S \ T, y i) then w S else 0
    feasible low ∧ feasible high ∧
      ∀ y, feasible y → mass low ≤ mass y ∧ mass y ≤ mass high := by sorry
