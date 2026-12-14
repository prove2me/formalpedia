-- Prove2me | Theorems.hex_d3.hex_0a.Thm_Renneson_FormalExchange_sum_by_class
-- name    : Renneson.FormalExchange.sum_by_class
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:22:00.814103+00:00
-- url     : https://prove2.me/theorems/d30a1add-9f77-5d7f-9ffc-2792179f09f7
-- title:
--   Every ordered pair lies in one of the sixteen listed classes
-- statement:
--   Let $M$ be any natural number and $G=\mathbb Z/M\mathbb Z$ (for $M=0$ this is $\mathbb Z$); for a finite set $X\subseteq G$ write $\sigma(X)=\sum_{x\in X}x$. Let $A\subseteq G$ be a **board** (`Board A`), meaning that (i) $A$ is **valid** (`Valid`), i.e. whenever $w:G\to\mathbb N$ satisfies $\sum_{x\in A}w(x)=|A|$ and $\sum_{x\in A}w(x)\,x=\sigma(A)$, one has $w(x)=1$ for every $x\in A$ (the only $|A|$-element multiset from $A$ with sum $\sigma(A)$ is $A$ itself), and (ii) doubling is injective on $A$: $x,y\in A$ and $2x=2y$ imply $x=y$, and assume that every center has at most six inputs (`SixBound A`): for every $c\in G$ the domain $D_c=\{x\in A:\ 2x-c\in A\}$ (`domain A c`) satisfies $|D_c|\le6$.
--
--   *Classes.* For $b,a\in G$, a **full exchange** from $b$ to $a$ (`FullRow`) is a pair $(P,Q)$ of disjoint subsets of $A$ with $|P|=|Q|$ and $2b+\sigma(P)=2a+\sigma(Q)$; its rank is $|P|$ and its type is $t(P,Q)=\mathbf 1[b\in P]+\mathbf 1[a\in Q]\in\{0,1,2\}$ (`rowType`). Write $F_{t,r}(b,a)$ (`fullAt A b a t r`) for the set of full exchanges from $b$ to $a$ of type $t$ and rank $r$. For an ordered pair $(b,a)$ of distinct elements of $A$, its **helpers** $H_{ba}$ (`helpers A b a`) are the $u\in A$ with $2b+u=2c+a$ for some $c\in A$ such that $b,c,u,a$ are pairwise distinct. The **class** of $(b,a)$ (`classTag`) is the pair $(m,j)$ in which the match type $m$ (`matchType`) is $0$ if there are $u,v\in A\setminus\{b,a\}$ with $u\neq v$ and $2b+u=2a+v$ (a proper match), otherwise $1$ if $F_{1,1}(b,a)\neq\emptyset$, otherwise $2$ if $F_{2,1}(b,a)\neq\emptyset$, and otherwise $-1$; and the helper index $j$ (`helpTag`) is $-2$ if $H_{ba}$ and $H_{ab}$ are both nonempty, and $|H_{ba}|+|H_{ab}|$ otherwise. Let $C_{m,j}$ (`classPairs A m j`) be the set of ordered pairs $(b,a)\in A\times A$ with $b\neq a$ and class $(m,j)$. Let $\mathcal C$ (`classes`) be the set of the sixteen pairs $(-1,-2)$, $(-1,0)$, $(-1,1)$, $(-1,2)$, $(-1,3)$, $(-1,4)$, $(-1,5)$, $(0,0)$, $(0,1)$, $(1,0)$, $(1,1)$, $(1,2)$, $(1,3)$, $(1,4)$, $(2,-2)$, $(2,0)$.
--
--   **Theorem.** For every additive commutative monoid $K$ and every function $f:G\times G\to K$,
--   $$\sum_{(m,j)\in\mathcal C}\ \sum_{(b,a)\in C_{m,j}}f(b,a)\;=\;\sum_{b\in A}\ \sum_{a\in A\setminus\{b\}}f(b,a).$$
--   The right side is `overPairs A f`. Since the sets $C_{m,j}$ are pairwise disjoint, the identity says that the sixteen classes in $\mathcal C$ cover all ordered pairs of distinct elements of $A$: on a board with at most six inputs per center, the class of every pair is one of those listed.
--
--   Role: this is the completeness of the list of possible indices in (E2) (Section 7.1). It gives the first relation of (E2), $\sum_{m,j}p_{m,j}=1$, and the helper relation, and it decomposes the exchange masses $R_{t,r}$ by class in `rank_identity`.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalExchange.sum_by_class` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalExchange/Totals.lean#L14-L23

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

variable [NeZero M] {m j : ℤ}

omit [NeZero M] in
theorem sum_by_class {K : Type*} [AddCommMonoid K]
    (board : Board A) (six : SixBound A) (f : ZMod M → ZMod M → K) :
    (∑ z ∈ classes.toFinset, ∑ p ∈ classPairs A z.1 z.2, f p.1 p.2) = overPairs A f := by sorry
end
end FormalExchange

end Renneson
