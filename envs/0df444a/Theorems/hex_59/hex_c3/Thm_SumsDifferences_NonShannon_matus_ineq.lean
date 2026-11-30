-- Prove2me | Theorems.hex_59.hex_c3.Thm_SumsDifferences_NonShannon_matus_ineq
-- name    : SumsDifferences.NonShannon.matus_ineq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:47:06.985166+00:00
-- url     : https://prove2.me/theorems/59c36800-2355-522b-a8a5-9833366bcc76
-- title:
--   Non Shannon: matus ineq
-- statement:
--   **Matúš's inequalities** (Theorem 3.4; F. Matúš, *Infinitely many information inequalities*,
--   2007):
--   for five random variables `a, b, c, d, z` (here `v 0, …, v 4`) on a finite probability space and
--   every `k ∈ ℕ`,
--   `(b,z‖a) + k·([abcd] + (a,z‖b) + (a,b‖z)) + k(k-1)/2·((a,c‖b) + (a,b‖c)) ≥ 0`, and the same with
--   `[acbd]` in place of `[abcd]`.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L270-L360
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L270-L360

module
public import Mathlib
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι G : Type*} [DecidableEq G] [Zero G]
set_option maxHeartbeats 2000000

theorem SumsDifferences.NonShannon.matus_ineq (k : ℕ) : ∀ (sw : Bool) {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (_hp : ∀ i ∈ s, 0 ≤ p i) (_hsum : ∑ i ∈ s, p i = 1) (v : Fin 5 → ι → G),
    0 ≤ matusL (HS s p v) k sw := by sorry
