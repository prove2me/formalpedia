-- Prove2me | Theorems.hex_d7.hex_d5.Thm_StableMatchingBounds_finiteEntropy_le_log_ncard_support
-- name    : StableMatchingBounds.finiteEntropy_le_log_ncard_support
-- status  : Proved
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:26:03.437095+00:00
-- url     : https://prove2.me/theorems/d7d55ee1-8cfd-58e1-b62c-c6f75b312631
-- title:
--   Entropy is bounded by the logarithm of support size
-- statement:
--   Let $p$ be a probability mass function with finite support $S$. Using natural logarithms,
--
--   $$
--   H(p)\le\log |S|.
--   $$
--
--   Only points with positive mass enter the entropy sum.
-- source:
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Preliminaries/FiniteEntropy.lean#L19-L58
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

theorem StableMatchingBounds.finiteEntropy_le_log_ncard_support {α : Type*} (p : PMF α)
    (hFinite : p.support.Finite) :
    finiteEntropy p hFinite ≤ Real.log (p.support.ncard : ℝ) := by sorry
