-- Prove2me | Theorems.hex_60.hex_1b.Thm_SATotalCoeffLB_L15_lossless_expander_exists
-- name    : SATotalCoeffLB.L15.lossless_expander_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:05:58.916603+00:00
-- url     : https://prove2.me/theorems/601bcdb5-6aba-5962-a5e0-786f1dcaf94a
-- title:
--   Existence of $(13,78)$-regular lossless bipartite expanders of every length $6r$
-- statement:
--   There is a constant $\delta\in(0,1]$ such that for every $r\ge1$ there is a bipartite multigraph with left vertex set $[6r]$ and right vertex set $[r]$, in which every left vertex $i$ has exactly $13$ (labelled, possibly repeated) neighbours $\mathrm{nbr}(i,0),\dots,\mathrm{nbr}(i,12)$, every right vertex has exactly $78$ incident edges (counted with multiplicity), and every set $S$ of left vertices with $|S|\le\delta\cdot 6r$ has at least $11|S|$ distinct neighbours:
--
--   $$|N(S)|\ \ge\ 11\,|S| = (1-\tfrac{2}{13})\cdot 13\,|S|.$$
--
--   Such graphs are $(\delta,\tfrac{2}{13})$-lossless expanders in the sense of Sipser–Spielman; the corresponding parity-check codes have rate at least $5/6$. The statement is proved by the probabilistic method (a union bound over small sets for a random graph made of $13$ random bijections $[6r]\to[r]\times[6]$).
-- source:
--   Burshtein–Miller / BHR05 Claim 6.4 as quoted in Dinur–Evra–Livne–Lubotzky–Mozes, Locally testable codes with constant rate, distance, and locality, arXiv:2111.04808, Claim 5.5 (random (c,d)-biregular graphs are (δ,γ)-expanders); here with c=13, d=78, γ=2/13.

import Mathlib

namespace SATotalCoeffLB.L15

theorem lossless_expander_exists :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ r : ℕ, 1 ≤ r →
      ∃ nbr : Fin (6 * r) → Fin 13 → Fin r,
        (∀ j : Fin r,
          (Finset.univ.filter fun p : Fin (6 * r) × Fin 13 => nbr p.1 p.2 = j).card = 78) ∧
        ∀ S : Finset (Fin (6 * r)), (S.card : ℝ) ≤ δ * (6 * r : ℕ) →
          11 * S.card ≤ (S.biUnion fun i => Finset.univ.image (nbr i)).card := by sorry

end SATotalCoeffLB.L15
