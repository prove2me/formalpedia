-- Prove2me | Theorems.hex_59.hex_04.Thm_SumsDifferences_NonShannon_companion_ineq
-- name    : SumsDifferences.NonShannon.companion_ineq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:48:31.893849+00:00
-- url     : https://prove2.me/theorems/5904fa7c-fada-4968-b3a5-e7d20861c720
-- title:
--   Non Shannon: companion ineq
-- statement:
--   **The Csirmaz–Csirmaz family of non-Shannon inequalities** (Theorem 3.5): for five random
--   variables `a, b, c, d, z`
--   (here `v 0, …, v 4`) on a finite probability space and every `k ∈ ℕ`,
--   `(a,b‖z) + k·([abcd] + (a,z‖b) + (b,z‖a)) + k(k-1)/2·((a,c‖b) + (b,c‖a)) ≥ 0`, and the same with
--   `[acbd]`.  Proof by induction on `k` (the second proof of Csirmaz–Csirmaz): replace `z` by a copy
--   over `(a, b)` and apply the inequality for `k` to the joint variables `(az, bz, cz, dz, cz)`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CompanionInequality.lean#L86-L175
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/CompanionInequality.lean#L86-L175

module
public import Mathlib
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Definitions.hex_40.hex_f5.Def_SumDifference_CompanionInequality
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
universe u v
variable {ι G : Type*} [DecidableEq G] [Zero G]
set_option maxHeartbeats 4000000

theorem SumsDifferences.NonShannon.companion_ineq (k : ℕ) : ∀ (sw : Bool) {G : Type u} [DecidableEq G] [Zero G] {ι : Type v}
    (s : Finset ι) (p : ι → ℝ) (_hp : ∀ i ∈ s, 0 ≤ p i) (_hsum : ∑ i ∈ s, p i = 1)
    (v : Fin 5 → ι → G), 0 ≤ compL (HS s p v) k sw := by sorry
