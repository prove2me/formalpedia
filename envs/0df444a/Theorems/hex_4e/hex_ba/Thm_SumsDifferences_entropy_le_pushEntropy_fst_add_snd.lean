-- Prove2me | Theorems.hex_4e.hex_ba.Thm_SumsDifferences_entropy_le_pushEntropy_fst_add_snd
-- name    : SumsDifferences.entropy_le_pushEntropy_fst_add_snd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:08:49.958359+00:00
-- url     : https://prove2.me/theorems/4eba9064-ea8d-42a1-a2a2-c9f4808376e8
-- title:
--   Sums Differences: entropy le push Entropy fst add snd
-- statement:
--   **Subadditivity of entropy, abstract form**: a law on a finite set of pairs has entropy at
--   most the sum of the entropies of its two marginals.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/JointEntropy.lean#L102-L177
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/JointEntropy.lean#L102-L177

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

theorem SumsDifferences.entropy_le_pushEntropy_fst_add_snd {K : Finset (α × β)} {P : α × β → ℝ}
    (hP : ∀ z ∈ K, 0 ≤ P z) (hsum : ∑ z ∈ K, P z = 1) :
    entropy K P ≤ pushEntropy K P Prod.fst + pushEntropy K P Prod.snd := by sorry
