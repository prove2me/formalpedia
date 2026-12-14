-- Prove2me | Theorems.hex_b3.hex_a5.Thm_Renneson_FormalExchange_sharp_of_board
-- name    : Renneson.FormalExchange.sharp_of_board
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:21:48.797021+00:00
-- url     : https://prove2.me/theorems/b3a5178e-2e01-5b6a-98d6-0bcd95ec981d
-- title:
--   The sharp balanced row estimates hold on every board (Lemma 4.1(i))
-- statement:
--   Let $M\ge1$ (`[NeZero M]`) and $G=\mathbb Z/M\mathbb Z$; for a finite set $X\subseteq G$ write $\sigma(X)=\sum_{x\in X}x$. Let $A\subseteq G$ be a **board** (`Board A`), meaning that (i) $A$ is **valid** (`Valid`), i.e. whenever $w:G\to\mathbb N$ satisfies $\sum_{x\in A}w(x)=|A|$ and $\sum_{x\in A}w(x)\,x=\sigma(A)$, one has $w(x)=1$ for every $x\in A$ (the only $|A|$-element multiset from $A$ with sum $\sigma(A)$ is $A$ itself), and (ii) doubling is injective on $A$: $x,y\in A$ and $2x=2y$ imply $x=y$.
--
--   **Theorem.** $A$ satisfies `Sharp A`, that is: for every finite index set $s$ whose elements are pairs of finite subsets of $G$ (the Lean type `Inventory M`; the index only labels rows), all maps $i\mapsto P_i$ and $i\mapsto Q_i$ from such pairs to finite subsets of $G$, and every $z\in G$, such that the rows form a family at fixed displacement $z$ (`Fixed A s P Q z`), namely for each $i\in s$ the sets $P_i,Q_i\subseteq A$ are disjoint and $\sigma(P_i)-\sigma(Q_i)=z$, and $i\mapsto(P_i,Q_i)$ is injective on $s$, and such that every row is balanced, $|P_i|=|Q_i|$ for all $i\in s$, writing $m_2=\#\{i\in s:\ |P_i|=2\}$ (`atRank s P 2`), we have
--   $$m_2\le 3,$$
--   and if in addition $|P_i|\ge2$ for every $i\in s$, then for each $e\in\{0,\ 3/512\}$
--   $$\sum_{i\in s}2^{-|P_i|-|Q_i|}\;\le\;\frac{67}{256}+e-e\,m_2 .$$
--
--   Here $2^{-p-q}$ is the mass of a row of sizes $(p,q)$ (`mass p q`, a rational number), $67/256=B$ and $3/512=\delta=(B-1/4)/2$ as in the paper. The displacement $z$ is arbitrary (it may be $0$), and rows of rank $0$ or $1$ are allowed in the first bound.
--
--   Role: this packages Lemma 4.1(i) ($m_2\le3$ and (S2)) for all row families that arise later. It is consumed by the per-pair estimates (E4) and (E5) of Section 7.2 (for instance `match_three`), by the unassisted proper-mass bound behind Proposition 7.1 and the case $n\ge100$ (`nine_of_large`), and by the center-cost argument for the center lemma (Lemma 5.1).
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalExchange.sharp_of_board` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalExchange/Standard.lean#L15-L20

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02

namespace Renneson

namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

variable [NeZero M]

theorem sharp_of_board (board : Board A) : Sharp A := by sorry
end
end FormalExchange

end Renneson
