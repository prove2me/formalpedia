-- Prove2me | Theorems.hex_92.hex_06.Thm_ContiguousCake597_Approximate_threshold_gadgets
-- name    : ContiguousCake597.Approximate.threshold_gadgets
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:04:31.737996+00:00
-- url     : https://prove2.me/theorems/920668b5-f989-50f4-88c8-e6059809be05
-- title:
--   Threshold-game gadgets for NOT, NOR and PURIFY ($\kappa<1/6$)
-- statement:
--   These are the gadget facts behind the PPAD-hardness of approximate equilibria in threshold games (Deligkas–Fearnley–Hollender–Melissourgos, Theorem 4.23). They are the threshold-game half of the hardness chain End-of-Line $\le$ Pure-Circuit $\le$ threshold games, which the cake-cutting paper cites to obtain the hardness of threshold games with $\kappa=1/12$.
--
--   Let $0\le\kappa<1/6$ and let $z\in[0,1]^V$ be a $\kappa$-threshold solution of a directed graph $G$. That is, at every vertex $v$ with incoming sum $s_v=\sum_{u\to v}z_u$:
--   - if $s_v>1/2+\kappa$ then $z_v\le\kappa$;
--   - if $s_v<1/2-\kappa$ then $z_v\ge 1-\kappa$.
--
--   Read $z_v\le\kappa$ as the bit $0$, read $z_v\ge1-\kappa$ as the bit $1$, and read anything in between as garbage.
--
--   1. **NOT.** Suppose the only in-neighbour of $v$ is $u$. If $u$ encodes $0$ then $v$ encodes $1$, and if $u$ encodes $1$ then $v$ encodes $0$.
--   2. **NOR.** Suppose the in-neighbours of $w$ are exactly two distinct vertices $u,u'$. If both encode $0$ then $w$ encodes $1$. If at least one of them encodes $1$ (whatever the other one is) then $w$ encodes $0$.
--   3. **PURIFY.** Suppose the in-neighbourhoods are as follows, with $u\ne b$:
--      $$N(a)=\{u\},\quad N(b)=\{a\},\quad N(d)=\{b\},\quad N(w)=\{d\},\quad N(c)=\{u,b\},\quad N(v)=\{c\}.$$
--      If $u$ encodes a bit, then $v$ and $w$ both encode that bit. In every case, at least one of $v,w$ encodes a bit.
--
--   Together these say that NOT, NOR and PURIFY gates of a Pure-Circuit instance can be simulated inside a threshold game whose in- and out-degrees are at most two.
--
--   **Formalization Note** In the PURIFY gadget, $w$ is reached from $u$ through four NOT steps ($u\to a\to b\to d\to w$), so it copies $u$. The node $c$ is a NOR of $u$ and its copy $b$, and $v$ is the NOT of $c$; this matches the proof of Theorem 4.23.
-- source:
--   Deligkas, Fearnley, Hollender, Melissourgos, Pure-Circuit: Tight Inapproximability for PPAD, arXiv:2209.15149v3, §4.5.2, Theorem 4.23 and Figure 2 (pp. 40–41); cited in Kawase–Roy–Sanpui STOC 2027 #597, §3 (hardness of threshold games)

import Definitions.hex_7c.hex_6f.Def_HZTractability_IsThresholdSol

namespace ContiguousCake597.Approximate

theorem threshold_gadgets (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ < 1/6) (G : HZTractability.ThrGraph)
    (z : Fin G.n → ℝ) (hz : HZTractability.IsThresholdSol κ G z) :
    (∀ u v : Fin G.n, (∀ t, G.adj t v = true ↔ t = u) →
      (z u ≤ κ → 1 - κ ≤ z v) ∧ (1 - κ ≤ z u → z v ≤ κ)) ∧
    (∀ u u' w : Fin G.n, u ≠ u' → (∀ t, G.adj t w = true ↔ (t = u ∨ t = u')) →
      (z u ≤ κ → z u' ≤ κ → 1 - κ ≤ z w) ∧ (1 - κ ≤ z u ∨ 1 - κ ≤ z u' → z w ≤ κ)) ∧
    (∀ u a b d c v w : Fin G.n, u ≠ b →
      (∀ t, G.adj t a = true ↔ t = u) → (∀ t, G.adj t b = true ↔ t = a) →
      (∀ t, G.adj t d = true ↔ t = b) → (∀ t, G.adj t w = true ↔ t = d) →
      (∀ t, G.adj t c = true ↔ (t = u ∨ t = b)) → (∀ t, G.adj t v = true ↔ t = c) →
      (z u ≤ κ → z v ≤ κ ∧ z w ≤ κ) ∧ (1 - κ ≤ z u → 1 - κ ≤ z v ∧ 1 - κ ≤ z w) ∧
        ((z v ≤ κ ∨ 1 - κ ≤ z v) ∨ (z w ≤ κ ∨ 1 - κ ≤ z w))) := by sorry

end ContiguousCake597.Approximate
