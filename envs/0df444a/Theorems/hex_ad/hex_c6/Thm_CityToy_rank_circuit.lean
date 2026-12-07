-- Prove2me | Theorems.hex_ad.hex_c6.Thm_CityToy_rank_circuit
-- name    : CityToy.rank_circuit
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-05T17:56:41.174745+00:00
-- url     : https://prove2.me/theorems/adc6478d-0bc0-5241-bdf7-c668fd0e8750
-- title:
--   Rank tests are small arithmetic circuits
-- statement:
--   Let $F$ be any field with decidable equality (not necessarily finite), let $m\in\mathbb N$, let $\kappa$ be a finite type with $n$ elements, and let $r\in\mathbb N$. There is an arithmetic circuit $C$ over $F$ with inputs indexed by $[m]\times\kappa$ such that
--   1. $|C|\le 50\,(m+n+1)^3$, and
--   2. for every matrix $X\in F^{m\times\kappa}$, $C$ accepts the entries of $X$ iff $\operatorname{rank}X<r$.
--
--   This makes the rank test an explicit polynomial-size distinguisher in the circuit model of the conjecture.
-- source:
--   K. Blackwell, M. Wootters, A Note on the Permuted Puzzles Toy Conjecture, https://arxiv.org/abs/2108.07885 (rank attack); E. Boyle, J. Holmgren, F. Ma, M. Weiss, On the Security of Doubly Efficient PIR, https://eprint.iacr.org/2021/1113 (independent attack); E. Boyle, Y. Ishai, R. Pass, M. Wootters, Can We Access a Database Both Locally and Privately?, TCC 2017, https://eprint.iacr.org/2017/567 (Toy Conjecture 4.6)

import Definitions.hex_d5.hex_ca.Def_CityToy

namespace CityToy

/-- **Rank tests are small circuits.** For every field `F`, every `m`, every finite column type
`κ` with `n` elements and every threshold `r`, some arithmetic circuit with at most
`50 (m + n + 1)³` gates accepts an `m × κ` matrix over `F`, given by its entries, iff its
rank is below `r` (e.g. by division-free Gaussian elimination with zero-test pivoting). -/
theorem rank_circuit (F : Type) [Field F] [DecidableEq F] (m : ℕ) (κ : Type) [Fintype κ]
    [DecidableEq κ] (r : ℕ) :
    ∃ C : Circuit F (Fin m × κ), C.size ≤ 50 * (m + Fintype.card κ + 1) ^ 3 ∧
      ∀ X : Matrix (Fin m) κ F, C.accepts (fun p => X p.1 p.2) = decide (X.rank < r) := by
  sorry

end CityToy
