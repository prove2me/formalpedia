-- Prove2me | Theorems.hex_8e.hex_ee.Thm_BoundedRandDistortion_fact_2_1_sandwich
-- name    : BoundedRandDistortion.fact_2_1_sandwich
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:42.198266+00:00
-- url     : https://prove2.me/theorems/8eee7ebf-14f0-5952-a4bc-9a405db84770
-- title:
--   Fact 2.1 — set, candidate and lottery fractions sandwich each other
-- statement:
--   For every $I\subsetneq C$, every lottery $D$ supported on $I$ and every $j\notin I$: $s_{I\succ j}\le\min_{i\in I}s_{i\succ j}\le s_{D\succ j}\le\max_{i\in I}s_{i\succ j}$ and $s_{j\succ I}\le\min_{i\in I}s_{j\succ i}\le s_{j\succ D}\le\max_{i\in I}s_{j\succ i}$.
--
--   Differences from the source:
--   - encoding: I ⊊ C as a hypothesis → no separate hypothesis; I ≠ C follows from j ∉ I; reason: the hypothesis is implied by another (trap 36); the instances are the same
--   - encoding: min_{i∈I}, max_{i∈I} → ⨅ and ⨆ over the finite subtype I; reason: I is nonempty because the lottery D is supported on it, so these are the minimum and maximum
-- source:
--   arXiv:2602.08871v2, Fact 2.1, p. 5 (PDF 7)

import Definitions.hex_7c.hex_6e.Def_BoundedRandDistortion_Election

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Fact 2.1 (arXiv:2602.08871v2, PDF p. 7). For `I ⊊ C`, a lottery `D` supported on `I` and
`j ∉ I`: `s_{I≻j} ≤ min_{i∈I} s_{i≻j} ≤ s_{D≻j} ≤ max_{i∈I} s_{i≻j}` and
`s_{j≻I} ≤ min_{i∈I} s_{j≻i} ≤ s_{j≻D} ≤ max_{i∈I} s_{j≻i}`.  `I ≠ C` follows from `j ∉ I`;
`I` is nonempty because `D` is a lottery supported on it, so the finite `⨅`/`⨆` are the
minimum and maximum over `I`. -/
theorem fact_2_1_sandwich {V C : Type*} [Fintype V] [Fintype C] [Nonempty V]
    (E : Election V C) (I : Finset C) (D : C → ℝ) (hD : IsLottery D)
    (hsupp : ∀ c, D c ≠ 0 → c ∈ I) (j : C) (hj : j ∉ I) :
    (sSetCand E I j ≤ ⨅ i : I, sPair E (i : C) j ∧
      ⨅ i : I, sPair E (i : C) j ≤ sLotCand E D j ∧
      sLotCand E D j ≤ ⨆ i : I, sPair E (i : C) j) ∧
    (sCandSet E j I ≤ ⨅ i : I, sPair E j (i : C) ∧
      ⨅ i : I, sPair E j (i : C) ≤ sCandLot E j D ∧
      sCandLot E j D ≤ ⨆ i : I, sPair E j (i : C)) := by sorry

end BoundedRandDistortion
