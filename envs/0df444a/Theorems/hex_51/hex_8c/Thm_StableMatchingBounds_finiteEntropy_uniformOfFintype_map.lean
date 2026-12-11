-- Prove2me | Theorems.hex_51.hex_8c.Thm_StableMatchingBounds_finiteEntropy_uniformOfFintype_map
-- name    : StableMatchingBounds.finiteEntropy_uniformOfFintype_map
-- status  : Proved
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:26:16.986129+00:00
-- url     : https://prove2.me/theorems/518ccdde-bff4-5d1f-ba1a-5537ddc4f99c
-- title:
--   Entropy of the image of a finite uniform distribution
-- statement:
--   Let $A$ be a nonempty finite type, $f:A\to B$, and $p$ the pushforward of the uniform law. With natural logs,
--
--   $$
--   H(p)=\log |A|-\frac1{|A|}\sum_{a\in A}\log|\{a':f(a')=f(a)\}|.
--   $$
--
--   The formal statement takes a finite-support witness for $p$.
-- source:
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Preliminaries/FiniteEntropy.lean#L77-L130
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Set.Card
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Definitions.hex_49.hex_8b.Def_StableMatchingBounds_Preliminaries_FiniteEntropy

open scoped ENNReal

open StableMatchingBounds

theorem StableMatchingBounds.finiteEntropy_uniformOfFintype_map {α β : Type*}
    [Fintype α] [Nonempty α] (f : α → β)
    (hFinite : ((PMF.uniformOfFintype α).map f).support.Finite) :
    finiteEntropy ((PMF.uniformOfFintype α).map f) hFinite =
      Real.log (Fintype.card α : ℝ) -
        (∑ a, Real.log (({a' : α | f a' = f a} : Set α).ncard : ℝ)) /
          (Fintype.card α : ℝ) := by sorry
