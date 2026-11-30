-- Prove2me | Theorems.hex_52.hex_a1.Thm_SumsDifferences_pushEntropy_pair_le
-- name    : SumsDifferences.pushEntropy_pair_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:03:51.9096+00:00
-- url     : https://prove2.me/theorems/52a10242-7005-438c-8be5-517e898e35b3
-- title:
--   Sums Differences: push Entropy pair le
-- statement:
--   **Subadditivity of entropy**: `H(f, g) ≤ H(f) + H(g)`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/JointEntropy.lean#L180-L195
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/JointEntropy.lean#L180-L195

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
variable {ι α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem SumsDifferences.pushEntropy_pair_le {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) (f : ι → α) (g : ι → β) :
    pushEntropy s p (fun i => (f i, g i)) ≤ pushEntropy s p f + pushEntropy s p g := by sorry
