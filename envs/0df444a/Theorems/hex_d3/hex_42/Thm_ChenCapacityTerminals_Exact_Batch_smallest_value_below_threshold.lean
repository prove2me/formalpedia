-- Prove2me | Theorems.hex_d3.hex_42.Thm_ChenCapacityTerminals_Exact_Batch_smallest_value_below_threshold
-- name    : ChenCapacityTerminals.Exact.Batch.smallest_value_below_threshold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:13:03.940945+00:00
-- url     : https://prove2.me/theorems/d3420736-811b-4ee1-944a-c8734481d840
-- title:
--   Theorem 3.2 output: the cheapest leaf shore below $U$ attains $\min_{s\in J}\lambda(r,s)$
-- statement:
--   This is the output guarantee of Theorem 3.2 of the source for one group: "It can also return a minimum sink side for the smallest value below $U$, if one exists." It is proved for one Lemma 3.1 region, with every flow call made by a lawful exact oracle. The proof of Theorem 3.2 adds: "Testing every leaf, rather than stopping at the first subthreshold witness, lets us retain the smallest value among all queried terminals."
--
--   Let $O$ be a lawful exact oracle, let $G$ be a valid directed network on $V$ with root $r\in V$, let $J\subseteq V\setminus\{r\}$, let $U>0$, and let $z\notin V$. Let:
--   1. $B$ be the region returned by one oracle call on the supersink network of Lemma 3.1;
--   2. $R$ be the restriction of $G$ to $B$ (arcs with head in $B$, other tails redirected to $r$);
--   3. $X_t$ be the shore returned by $O$ on the leaf query $(R,r,t)$, for $t\in J\cap B$.
--
--   If $t\in J\cap B$ has the cheapest leaf shore, $f(X_t)\le f(X_s)$ for all $s\in J\cap B$, and $f(X_t)<U$, then $X_t$ is an $r$-$t$ sink side of $G$ attaining the smallest pair value of the group:
--   $$
--   f(X_t)=\min_{s\in J}\lambda(r,s).
--   $$
--
--   **Formalization Note.** The supersink network is `enclosureNetwork G J U z`. The conclusion states that $X_t$ is a `PairSide` for $t$ and that $f(X_t)\le f(W)$ for every $r$-$s$ side $W$ and every $s\in J$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Theorem 3.2 ('It can also return a minimum sink side for the smallest value below U, if one exists') and its proof ('Testing every leaf ... lets us retain the smallest value among all queried terminals').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Batch

theorem smallest_value_below_threshold (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hG : G.Valid) (r : ℕ) (hr : r ∈ G.vertices)
    (J : Finset ℕ) (hJ : J ⊆ G.vertices \ {r}) (U : ℝ) (hU : 0 < U)
    (z : ℕ) (hz : z ∉ G.vertices) :
    let B : Finset ℕ := (O ⟨enclosureNetwork G J U z, r, z⟩).shore.erase z
    let R : Network := ⟨insert r B, (G.arcs.filter (fun e => e.head ∈ B)).map
        (fun e => ⟨if e.tail ∈ B then e.tail else r, e.head, e.capacity⟩)⟩
    -- the leaf answers: one oracle shore per surviving terminal t ∈ J ∩ B
    let X : ℕ → Finset ℕ := fun t => (O ⟨R, r, t⟩).shore
    -- if the cheapest leaf answer is below U, it is a minimum sink side for the smallest
    -- pair value over the whole group J
    ∀ t ∈ J ∩ B, (∀ s ∈ J ∩ B, cut G (X t) ≤ cut G (X s)) → cut G (X t) < U →
      PairSide G r t (X t) ∧ ∀ s ∈ J, ∀ W, PairSide G r s W → cut G (X t) ≤ cut G W := by sorry

end ChenCapacityTerminals.Exact.Batch
