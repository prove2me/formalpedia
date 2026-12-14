-- Prove2me | Theorems.hex_a3.hex_dd.Thm_Renneson_FormalExchange_common_Q_bound
-- name    : Renneson.FormalExchange.common_Q_bound
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:22:03.33132+00:00
-- url     : https://prove2.me/theorems/a3dde25b-722a-54e9-a0ee-fbf5eda49800
-- title:
--   Higher exchanges sharing $j$ negative labels have mass at most $L_j$
-- statement:
--   Let $M\ge1$ (`[NeZero M]`) and $G=\mathbb Z/M\mathbb Z$; for a finite set $X\subseteq G$ write $\sigma(X)=\sum_{x\in X}x$. Let $A\subseteq G$ be a **board** (`Board A`), meaning that (i) $A$ is **valid** (`Valid`), i.e. whenever $w:G\to\mathbb N$ satisfies $\sum_{x\in A}w(x)=|A|$ and $\sum_{x\in A}w(x)\,x=\sigma(A)$, one has $w(x)=1$ for every $x\in A$ (the only $|A|$-element multiset from $A$ with sum $\sigma(A)$ is $A$ itself), and (ii) doubling is injective on $A$: $x,y\in A$ and $2x=2y$ imply $x=y$.
--
--   Let $b,a\in G$ be arbitrary. A full exchange from $b$ to $a$ is a pair $(P,Q)$ of disjoint subsets of $A$ with $|P|=|Q|$ and $2b+\sigma(P)=2a+\sigma(Q)$; let $\mathcal H(b,a)$ (`higher A b a`) be the set of those with $|P|\ge2$. Let $s$ be a finite set of pairs $(P,Q)$ of finite subsets of $G$ (Lean type `Inventory M`) with $s\subseteq\mathcal H(b,a)$.
--
--   Let $j$ be an integer with $j\ge1$, and let $H\subseteq G$ be a finite set with $|H|=j$ (formally $|H|$ equals the natural number `j.toNat`, which is $j$ because $j\ge1$) such that $H\subseteq Q$ for every $(P,Q)\in s$.
--
--   **Theorem.**
--   $$\sum_{(P,Q)\in s}\frac{1}{4^{|P|}}\;\le\;L_j:=\begin{cases}9/64, & j=1,\\ 2^{-(j+2)}, & j\ge2.\end{cases}$$
--
--   The left side is the real number `rMass s` (each exchange of rank $r$ carries mass $4^{-r}$) and $L_j$ is `helperLimit j`. The proof strips the common labels $H$: for $j=1$ the residual rows have gain one and the bound $9/32$ of Lemma 4.1(ii) applies, for $j\ge2$ the imbalance is at least two and the separation inequality (S1) gives $1/4$; restoring the $j$ stripped positions costs a factor $2^{-j}$.
--
--   Role: in Section 7.2 the higher rows at a pair $(b,a)$ are split into endpoint rows ($a\in Q$) and the others. Applied with $H=H_{ba}$, which lies in $Q$ for every non-endpoint row by (E1), it gives the proper-mass bound $F_{\mathrm{proper}}\le L_j$ of (E6); applied with $H=\{a\}$ and $j=1$ it gives the endpoint bound $9/64$ of (E7). These pointwise bounds become the proper-limit, endpoint and joint rows of the exchange profile used in Section 9.6.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalExchange.common_Q_bound` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalExchange/Common.lean#L15-L42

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

variable [NeZero M] {s : Finset (Inventory M)}
variable {j : ℤ}

theorem common_Q_bound (board : Board A) (sub : s ⊆ higher A b a) (H : Finset (ZMod M))
    (size : H.card = j.toNat) (pos : 1 ≤ j) (fixed : ∀ i ∈ s, H ⊆ i.2) :
    rMass s ≤ helperLimit j := by sorry
end
end FormalExchange

end Renneson
