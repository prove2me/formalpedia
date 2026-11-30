-- Prove2me | Theorems.hex_91.hex_6e.Thm_SumsDifferences_entropy_add_pushEntropy_mid_le
-- name    : SumsDifferences.entropy_add_pushEntropy_mid_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:17:46.881276+00:00
-- url     : https://prove2.me/theorems/916e7825-0017-54c6-ad9f-afcccd322d36
-- title:
--   Sums Differences: entropy add push Entropy mid le
-- statement:
--   **Submodularity, abstract form.**  For a law `P` on a finite set of triples,
--   `H(XYZ) + H(Y) ≤ H(XY) + H(YZ)`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CondEntropy.lean#L108-L250
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CondEntropy.lean#L108-L250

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

theorem SumsDifferences.entropy_add_pushEntropy_mid_le {K : Finset (α × β × γ)} {P : α × β × γ → ℝ}
    (hP : ∀ z ∈ K, 0 ≤ P z) (hsum : ∑ z ∈ K, P z = 1) :
    entropy K P + pushEntropy K P (fun z => z.2.1)
      ≤ pushEntropy K P (fun z => (z.1, z.2.1)) + pushEntropy K P (fun z => (z.2.1, z.2.2)) := by sorry
