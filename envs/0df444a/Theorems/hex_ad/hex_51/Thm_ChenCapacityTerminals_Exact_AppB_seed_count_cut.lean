-- Prove2me | Theorems.hex_ad.hex_51.Thm_ChenCapacityTerminals_Exact_AppB_seed_count_cut
-- name    : ChenCapacityTerminals.Exact.AppB.seed_count_cut
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:14:55.672148+00:00
-- url     : https://prove2.me/theorems/ad510c60-7970-59c2-b726-4c639c6042e9
-- title:
--   Prop. B.1: with $j$ of $k$ seeds present the cut is at least $2j+3j(k-j)$, more than $L=2k$ when $0<j<k$
-- statement:
--   This formalizes the seed-counting step of the uniqueness argument in the proof of Proposition B.1 of the source, "The optimal cut". The construction has $k$ copies, each with a base triple containing the seed $x$ and the vertex $q$, and the arc $q\to x$ of capacity two. Moreover, "For each ordered pair of distinct copies, the seed $x$ and its two distinguished leaves in the first copy each send one unit to the seed in the second." The source then argues: "If exactly $j$ seeds are present, all vertices belonging to seedless copies are therefore absent. For $0<j<k$ the $j$ base arcs and the arcs from the three donors of each absent copy give a cut value at least $2j+3j(k-j)$. Its excess over $L$ is $(k-j)(3j-2)>0$."
--
--   Let $G$ be a valid network, meaning every arc has endpoints in the vertex set and nonnegative capacity. Let $X$ be a vertex set and $f(X)$ the total capacity entering $X$. Index the copies by $c<k$. Copy $c$ has a seed $x_c$, a vertex $q_c$ and three donors $\delta_c(0),\delta_c(1),\delta_c(2)$ (the seed and its two distinguished leaves). The seeds are pairwise distinct, and so are all the donors. Suppose that $G$ contains:
--   1. an arc $q_c\to x_c$ of capacity $2$ for every $c$;
--   2. an arc $\delta_{c'}(t)\to x_c$ of capacity $1$ for all $c\ne c'$ and $t<3$.
--
--   Let $P$ be a set of $j=|P|$ copies whose seeds lie in $X$, with $q_c\notin X$ for $c\in P$. Suppose every donor of every copy outside $P$ lies outside $X$. Then
--   $$
--   f(X)\ \ge\ 2j+3j(k-j),
--   $$
--   and if $0<j<k$ this exceeds $L=2k$:
--   $$
--   f(X)\ >\ 2k .
--   $$
--
--   In Proposition B.1 the optimal side $X$ costs exactly $L=2k$, so a side containing some but not all seeds is never optimal.
--
--   **Formalization Note.** The donors are given as a function `donor : ℕ → Fin 3 → ℕ`, injective on copies below $k$. The cut is the mission's `cut G X`. Arcs are counted as distinct values of arc records, which suffices here because the counted arcs have pairwise distinct endpoints.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix B, proof of Proposition B.1: base arc q -> x of capacity two and cross-copy donors (p. 14); 'The optimal cut' (p. 15: 'For 0 < j < k the j base arcs and the arcs from the three donors of each absent copy give a cut value at least 2j + 3j(k - j). Its excess over L is (k - j)(3j - 2) > 0').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact Finset

namespace ChenCapacityTerminals.Exact.AppB

theorem seed_count_cut (G : Network) (hG : G.Valid) (X : Finset ℕ) (k : ℕ) (x q : ℕ → ℕ)
    (donor : ℕ → Fin 3 → ℕ) (P : Finset ℕ) (hP : P ⊆ range k)
    -- seeds of distinct copies are distinct, and so are the three donors of all copies
    (hx : Set.InjOn x (range k))
    (hdon : ∀ c c' t t', c < k → c' < k → donor c t = donor c' t' → c = c' ∧ t = t')
    -- P is the set of copies whose seed lies in X; their q lies outside X, and every donor of an
    -- absent copy lies outside X
    (hxX : ∀ c ∈ P, x c ∈ X) (hqX : ∀ c ∈ P, q c ∉ X)
    (hdX : ∀ c ∈ range k, c ∉ P → ∀ t, donor c t ∉ X)
    -- the base arc q → x of capacity two in every copy, and one unit from each donor of a copy
    -- to the seed of every other copy
    (hbase : ∀ c < k, (⟨q c, x c, 2⟩ : Arc) ∈ G.arcs)
    (hdarc : ∀ c < k, ∀ c' < k, c ≠ c' → ∀ t, (⟨donor c' t, x c, 1⟩ : Arc) ∈ G.arcs) :
    -- with j = |P| seeds present the cut is at least 2j + 3j(k - j) ...
    (((2 * P.card + 3 * P.card * (k - P.card) : ℕ) : ℝ) ≤ cut G X) ∧
    -- ... which exceeds L = 2k when 0 < j < k
    (0 < P.card → P.card < k → (2 * k : ℝ) < cut G X) := by sorry

end ChenCapacityTerminals.Exact.AppB
