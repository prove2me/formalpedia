-- Prove2me | Theorems.hex_d8.hex_f7.Thm_KSumFreeDilatesSharp_one_sided_k2_exact_bound
-- name    : KSumFreeDilatesSharp.one_sided_k2_exact_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:18:26.841319+00:00
-- url     : https://prove2.me/theorems/d8f7c807-4f03-509a-bbca-ef1c69bbfe74
-- title:
--   One sided k2 exact bound: Headline Theorem 2b: Constructive exact sharp `d_2(A) <= 2` for ALL finite
-- statement:
--   Headline Theorem 2b: Constructive exact sharp `d_2(A) <= 2` for ALL finite
--       sets `A = 0 :: xs` of nonnegative integers (`0 in A`). Produces an explicit
--       duplicate-free list `W` of length `2 * |A| - 2` whose elements are all
--       strictly positive members of `2A - A`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KSumFreeDilatesSharp.one_sided_k2_exact_bound` from `lean/KSumFreeDilatesSharp.lean` (`ARR-2026-57BP7YTQM8956TRP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Adaptive Hybrid Two-Set Dilate Bounds (C_3=24, C_4=864), Exponential O(log s) Compression of One-Sided Dilates, Exact Sharp Quantitative L^1 Stability of Contin", AIRR.SCIENCE record ARR-2026-57BP7YTQM8956TRP, https://airr.science/papers/ARR-2026-57BP7YTQM8956TRP/ (DOI: 10.5281/zenodo.24731715) — lean/KSumFreeDilatesSharp.lean#L377-L432

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem KSumFreeDilatesSharp.one_sided_k2_exact_bound (xs : List Nat) (hinc : strictIncFrom 0 xs) :
    let A := 0 :: xs
    let s := lastWith 0 xs
    let W := xs ++ revMapSub (2 * s) (initWith 0 xs)
    listNodup W ∧
    W.length = 2 * A.length - 2 ∧
    (∀ w, w ∈ W → 0 < w ∧ ∃ a b, a ∈ A ∧ b ∈ A ∧ 2 * a = w + b) := by sorry
