-- Prove2me | Theorems.hex_97.hex_3b.Thm_SumsDifferences_condEntropy_nonneg
-- name    : SumsDifferences.condEntropy_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:26.116074+00:00
-- url     : https://prove2.me/theorems/973b80c4-ba82-45ca-ac03-933e615183ae
-- title:
--   Sums Differences: cond Entropy nonneg
-- statement:
--   Conditional entropy is nonnegative.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CondEntropy.lean#L290-L294
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CondEntropy.lean#L290-L294

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι α β γ δ : Type*}
variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem SumsDifferences.condEntropy_nonneg {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (f : ι → α) (g : ι → β) : 0 ≤ condEntropy s p f g := by sorry
