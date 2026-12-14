-- Prove2me | Theorems.hex_a7.hex_3b.Thm_Renneson_FormalExchange_weighted_identity
-- name    : Renneson.FormalExchange.weighted_identity
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:22:03.593306+00:00
-- url     : https://prove2.me/theorems/a73be9d8-07d0-5e81-bffe-fadf9d9a89ee
-- title:
--   Class-weighted masses equal class averages of per-pair row weights
-- statement:
--   Let $M\ge1$ (`[NeZero M]`) and $G=\mathbb Z/M\mathbb Z$; for a finite set $X\subseteq G$ write $\sigma(X)=\sum_{x\in X}x$. Let $A\subseteq G$ be a **board** (`Board A`), meaning that (i) $A$ is **valid** (`Valid`), i.e. whenever $w:G\to\mathbb N$ satisfies $\sum_{x\in A}w(x)=|A|$ and $\sum_{x\in A}w(x)\,x=\sigma(A)$, one has $w(x)=1$ for every $x\in A$ (the only $|A|$-element multiset from $A$ with sum $\sigma(A)$ is $A$ itself), and (ii) doubling is injective on $A$: $x,y\in A$ and $2x=2y$ imply $x=y$. Write $n=|A|$ and $d=n(n-1)/2$ (`pairs n`, a natural-number quotient, exact here), viewed as a real number. All fractions below are real divisions (with Lean's convention $x/0=0$, so every normalized quantity is $0$ when $n\le1$).
--
--   *Exchanges and classes.* For $b,a\in G$, a **full exchange** from $b$ to $a$ (`FullRow`) is a pair $(P,Q)$ of disjoint subsets of $A$ with $|P|=|Q|$ and $2b+\sigma(P)=2a+\sigma(Q)$; its rank is $|P|$ and its type is $t(P,Q)=\mathbf 1[b\in P]+\mathbf 1[a\in Q]\in\{0,1,2\}$ (`rowType`). Write $F_{t,r}(b,a)$ (`fullAt A b a t r`) for the set of full exchanges from $b$ to $a$ of type $t$ and rank $r$, and $\mathcal H(b,a)$ (`higher A b a`) for the set of all full exchanges from $b$ to $a$ of rank at least $2$. For an ordered pair $(b,a)$ of distinct elements of $A$, its **helpers** $H_{ba}$ (`helpers A b a`) are the $u\in A$ with $2b+u=2c+a$ for some $c\in A$ such that $b,c,u,a$ are pairwise distinct. The **class** of $(b,a)$ (`classTag`) is the pair $(m,j)$ in which the match type $m$ (`matchType`) is $0$ if there are $u,v\in A\setminus\{b,a\}$ with $u\neq v$ and $2b+u=2a+v$ (a proper match), otherwise $1$ if $F_{1,1}(b,a)\neq\emptyset$, otherwise $2$ if $F_{2,1}(b,a)\neq\emptyset$, and otherwise $-1$; and the helper index $j$ (`helpTag`) is $-2$ if $H_{ba}$ and $H_{ab}$ are both nonempty, and $|H_{ba}|+|H_{ab}|$ otherwise. Let $C_{m,j}$ (`classPairs A m j`) be the set of ordered pairs $(b,a)\in A\times A$ with $b\neq a$ and class $(m,j)$.
--
--   *Admissible higher ranks.* For integers $m,j$ let $\mathrm{Adm}(m,j)$ (`higherRanks n m j`) be the set of pairs $(t,r)$ of natural numbers with $t\le2$, $r\ge2$, $2r+2\le n+t$, and, when $t=0$, also $j\neq-2$, $r\ge\max(j,0)$ and $(m,j)\neq(0,1)$. The class masses (`classMass`, the coordinates $x_{m,j,t,r}$ of `profile A`) are
--   $$x_{m,j,t,r}=\frac{1}{2d\cdot4^{r}}\sum_{(b,a)\in C_{m,j}}|F_{t,r}(b,a)|\quad(r\ge2),\qquad x_{m,j,t,r}=0\quad(r\le1).$$
--   **Theorem.** For all integers $m,j$ and every function $f:\mathbb N\times\mathbb N\to\mathbb R$,
--   $$\sum_{(t,r)\in\mathrm{Adm}(m,j)}f(t,r)\,x_{m,j,t,r}\;=\;\frac{1}{2d}\sum_{(b,a)\in C_{m,j}}\ \sum_{(P,Q)\in\mathcal H(b,a)}\frac{f\bigl(t(P,Q),|P|\bigr)}{4^{|P|}}.$$
--   The left side is `weightedMass n (profile A) m j f`; the right side is `classAvg A m j (rowWeight A f)`, the sum over the class of the per-pair row weights divided by $2d$.
--
--   The content is that on a board every higher exchange at a pair of class $(m,j)$ has an admissible (type, rank) pair, so restricting the class variables to $\mathrm{Adm}(m,j)$ loses no mass.
--
--   Role: this transfers any pointwise bound on the higher rows of a single pair to the normalized class variables, as in Section 9.6 (i) ('summing every individual bound within its class and dividing by $d$'). It yields the count, mass and proper-mass identities behind the rows (E3)–(E7) of the exchange profile, such as `match_three`.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalExchange.weighted_identity` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalExchange/Weights.lean#L88-L105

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

variable {m j : ℤ}

theorem weighted_identity [NeZero M] (board : Board A) (m j : ℤ) (f : ℕ → ℕ → ℝ) :
    weightedMass A.card (profile A) m j f = classAvg A m j (rowWeight A f) := by sorry
end
end FormalExchange

end Renneson
