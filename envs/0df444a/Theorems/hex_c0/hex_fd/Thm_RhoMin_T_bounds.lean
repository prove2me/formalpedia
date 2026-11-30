-- Prove2me | Theorems.hex_c0.hex_fd.Thm_RhoMin_T_bounds
-- name    : RhoMin.T_bounds
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T10:50:42.648463+00:00
-- url     : https://prove2.me/theorems/c0fdfada-5a9f-4510-9c1f-364e34ab50eb
-- title:
--   Bounds for the balanced family $T(r)$
-- statement:
--   Positions are natural numbers and a permutation is given by its value function $f : \mathbb N \to \mathbb N$. The digraph $D_f$ on $\mathbb N$ has an arc $u \to v$ when $|u - v| = 1$ and $u$ is even (a P-edge leaving its even end), or when $|f(u) - f(v)| = 1$ and $u$ is odd (a V-edge leaving its odd end). A **path** is a sequence of distinct positions in which each step is an arc.
--
--   For a set $S$ of positions with corners $c, w$: $R$ **bounds the paths** of $S$ if every path inside $S$ has at most $R$ vertices; $L$ **bounds the corner paths** if every path inside $S$ with an end at $c$ or at $w$ has at most $L$ vertices; $M$ **bounds the corner pairs** if any two vertex-disjoint paths inside $S$, the first with an end at $c$ and the second with an end at $w$, have at most $M$ vertices in total.
--
--   For odd $r$ let $T(r)$ be the interior of size $r$ defined recursively: $T(r)$ is the identity for $r \le 7$, and for $r \ge 9$ it is the chain $\mathrm{Ch}(T(a), T(b); 1)$, where $(a, b)$ is the balanced split of $r - 7$ into two odd numbers.
--
--   Let $k \ge 0$ and let $r$ be odd with $r < 2^{k+3}$. Then, for a block carrying a copy of $T(r)$,
--
--   $$
--   R(T(r)) \le 14k + 14, \qquad L(T(r)) \le 7k + 7, \qquad M(T(r)) \le 14k + 14 .
--   $$
--
--   **Formalization Note** The block is $\{q, \dots, q + r - 1\}$ for an even offset $q$, with corners $q$ and $q + r - 1$, in the digraph $D_f$ of any $f$ with $f(q + i) = q + T(r)(i)$ for $i < r$; the three inequalities are the predicates `BoundR`, `BoundL`, `BoundM`.
-- source:
--   "The longest properly coloured path in the union of two Hamiltonian paths has logarithmic order", draft paper, 2026 (unpublished; no public link yet), p. 10, Proposition 7.2

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Definitions.hex_e2.hex_48.Def_RhoMin_Orient
import Definitions.hex_32.hex_1e.Def_RhoMin_Gadget
import Definitions.hex_e4.hex_fe.Def_RhoMin_Every
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Inv
open RhoMin

theorem RhoMin.T_bounds : ∀ (k r : ℕ) (f : ℕ → ℕ) (q : ℕ), r % 2 = 1 → r < 2 ^ (k + 3) → q % 2 = 0 →
    (∀ i < r, f (q + i) = q + T r i) →
    Bnd f (Finset.Ico q (q + r)) q (q + r - 1) (14 * k + 14) (7 * k + 7) (14 * k + 14) := by sorry
