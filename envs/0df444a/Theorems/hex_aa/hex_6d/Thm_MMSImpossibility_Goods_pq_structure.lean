-- Prove2me | Theorems.hex_aa.hex_6d.Thm_MMSImpossibility_Goods_pq_structure
-- name    : MMSImpossibility.Goods.pq_structure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:11:06.503476+00:00
-- url     : https://prove2.me/theorems/aa6d5cf1-7e5c-4551-9e63-d8322ff77217
-- title:
--   Structure of the bundles containing $P$ and $Q$ (proof of Proposition 8)
-- statement:
--   This is the structural step of the proof of Proposition 8.
--
--   Let $n \ge 2^{16}$, $k = 8\lceil \log_2 n\rceil$, and consider the instance of §2.1 in which the $n$ agents have distinct types $S_i = S(\sigma(i))$ coming from balanced words $\sigma(i) \in L_k$. Let $(B_1,\dots,B_n)$ be an allocation in which every agent receives $v_{S_i}(B_i) \ge \mu - \ell$, where $\mu = 3T$ and $\ell = k/24$. Let $B_P$ and $B_Q$ be the bundles containing the goods $P$ and $Q$, and put
--
--   $$F = \{ j \in \{0,\dots,2k-1\} : X_j, Y_j \in B_P \cup B_Q\}, \qquad g = |\{h : G_h \in B_P\cup B_Q\}|.$$
--
--   Then:
--
--   1. $B_P$ and $B_Q$ have different recipients;
--   2. for every label $j$, $X_j \in B_P\cup B_Q$ if and only if $Y_j \in B_P \cup B_Q$;
--   3. $|F| + g = k$.
--
--   The reason is that every other bundle consists of a single $D_t$ or of one $Z_j$ together with low goods of auxiliary weight exactly $H$, which by Lemma 7 are a single $G_h$ or a matched pair $\{X_{j'}, Y_{j'}\}$; counting the $2k$ bundles containing $Z$-goods gives $|F| = k - g$. These facts feed equation (4) and the final distance argument.
-- source:
--   Ezra–Garbuz 2026, Improved Impossibility Bounds for Maximin Share Allocations, STOC 2027 submission #115, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/115.pdf, proof of Proposition 8, paragraph "The bundles containing P and Q" (PDF pp. 8–9, printed pp. 8–9)

import Mathlib
import Definitions.hex_4e.hex_1c.Def_MMSImpossibility_Goods_Instance

namespace MMSImpossibility.Goods

/-- Proof of Proposition 8, "The bundles containing P and Q" (PDF pp. 8–9), in the setting of
the proof of Proposition 8: `n ≥ 2^16`, `k = 8⌈log₂ n⌉`, distinct balanced types, and an
allocation `A` giving every agent at least `µ - ℓ`. With `p`, `q` the items `P`, `Q` and
`B_P`, `B_Q` their bundles:
1. `B_P` and `B_Q` have different recipients;
2. for every label `j`, `X_j ∈ B_P ∪ B_Q` iff `Y_j ∈ B_P ∪ B_Q`;
3. `|F| + g = k`, where `F = {j : X_j, Y_j ∈ B_P ∪ B_Q}` and `g = |{h : G_h ∈ B_P ∪ B_Q}|`. -/
theorem pq_structure (n : ℕ) (hn : 2 ^ 16 ≤ n) (σ : Fin n → (Fin (kOf n) → Fin 2))
    (hσ : ∀ i, σ i ∈ balancedWords (kOf n)) (hinj : Function.Injective σ)
    (A : Fin (n + 5 * kOf n) → Fin n)
    (hA : ∀ i, mu (kOf n) - ell (kOf n) ≤ valuation n σ i (bundle A i))
    (p q : Fin (n + 5 * kOf n)) (hp : decode n (kOf n) p = Good.P)
    (hq : decode n (kOf n) q = Good.Q) :
    A p ≠ A q ∧
    (∀ j : Fin (2 * kOf n), Contains (bundle A (A p) ∪ bundle A (A q)) (Good.X j) ↔
      Contains (bundle A (A p) ∪ bundle A (A q)) (Good.Y j)) ∧
    (Fset (bundle A (A p)) (bundle A (A q))).card + gCount (bundle A (A p)) (bundle A (A q))
      = kOf n := by sorry

end MMSImpossibility.Goods
