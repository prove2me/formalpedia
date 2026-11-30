-- Prove2me | Theorems.hex_5c.hex_0f.Thm_ChenCapacityTerminals_Exact_AppB_padding_excluded
-- name    : ChenCapacityTerminals.Exact.AppB.padding_excluded
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:10:28.746345+00:00
-- url     : https://prove2.me/theorems/5c0f1b27-0619-5b7d-98de-afb3459bbe92
-- title:
--   Prop. B.1: a side of cost $\le L$ contains no guard and no padding vertex ($4d+1>L$ units into $v_1$, $H$ from $v_1$)
-- statement:
--   This formalizes the exclusion of guards and padding from cheap sides in the proof of Proposition B.1 of the source, "The optimal cut". The construction uses "$4d+1$ guards, each receiving $H$ from $r$", and padding sets $v_1,\dots,v_s$ in which "every guard sends one unit to $v_1$, and $v_1$ sends $H$ to every $v_j$ with $j>1$". The source argues: "A rooted side of cost at most $L$ cannot contain a vertex reached from $r$ by a path of $H$-arcs. This excludes the guards ... The padding is excluded as well. If $v_1$ belongs to the side it receives $4d+1>L$ from the guards, and otherwise any included $v_j$ receives $H$ from $v_1$."
--
--   Let $G$ be a valid network, meaning every arc has endpoints in the vertex set and nonnegative capacity. Let $r$ be the root, and let $X$ be a vertex set with $r\notin X$ whose cut $f(X)$, the capacity entering $X$, satisfies $f(X)\le L$. Assume $L<H$ and $L<4d+1$. Suppose:
--   1. there are $4d+1$ guards $g$, each with an arc $r\to g$ of capacity $H$;
--   2. each guard has its own arc of capacity $1$ into $v_1$;
--   3. $v_1$ has an arc of capacity $H$ to each $v_j$, $1<j\le s$.
--
--   Then $X$ contains no guard and no padding vertex $v_1,\dots,v_s$.
--
--   In Proposition B.1, $L=4d$ and $H=10L$, so every side of cost at most the optimum avoids the guards and all padding sets.
--
--   **Formalization Note.** The padding vertices are indexed from $0$ as `v 0, …, v (s-1)`, so `v 0` is the source's $v_1$. The guard arcs into $v_1$ are distinct arc records, expressed as a sublist of `G.arcs`. The cut is the mission's `cut G X`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix B, proof of Proposition B.1: guards and padding sets (p. 14) and 'The optimal cut' (p. 15: 'The padding is excluded as well. If v1 belongs to the side it receives 4d + 1 > L from the guards, and otherwise any included vj receives H from v1').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

namespace ChenCapacityTerminals.Exact.AppB

theorem padding_excluded (G : Network) (hG : G.Valid) (X : Finset ℕ) (r d s : ℕ) (L H : ℝ) (hLH : L < H)
    (hr : r ∉ X) (hcut : cut G X ≤ L) (hL : L < 4 * d + 1)
    -- 4d + 1 guards, each receiving a heavy arc from the root
    (guards : List ℕ) (hlen : guards.length = 4 * d + 1)
    (hheavy : ∀ g ∈ guards, (⟨r, g, H⟩ : Arc) ∈ G.arcs)
    -- a padding set v 0, …, v (s-1) (v 0 is the paper's v₁): every guard sends one unit to v 0
    -- (distinct arc records), and v 0 sends H to every other v j
    (v : ℕ → ℕ) (hunit : (guards.map fun g => (⟨g, v 0, 1⟩ : Arc)).Sublist G.arcs)
    (hpad : ∀ j, 0 < j → j < s → (⟨v 0, v j, H⟩ : Arc) ∈ G.arcs) :
    -- a side of cost at most L contains no guard and no padding vertex
    (∀ g ∈ guards, g ∉ X) ∧ ∀ j < s, v j ∉ X := by sorry

end ChenCapacityTerminals.Exact.AppB
