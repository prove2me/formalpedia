-- Prove2me | Theorems.hex_54.hex_19.Thm_Renneson_FormalExchange_match_three
-- name    : Renneson.FormalExchange.match_three
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:22:03.551871+00:00
-- url     : https://prove2.me/theorems/54192af8-6c32-586c-84d6-57438765d3eb
-- title:
--   Matched classes: $X_3(j)+2X_2(j)\le(3-j)\,p_{0,j}$ (E4)
-- statement:
--   Let $M\ge1$ (`[NeZero M]`) and $G=\mathbb Z/M\mathbb Z$; for a finite set $X\subseteq G$ write $\sigma(X)=\sum_{x\in X}x$. Let $A\subseteq G$ be a **board** (`Board A`), meaning that (i) $A$ is **valid** (`Valid`), i.e. whenever $w:G\to\mathbb N$ satisfies $\sum_{x\in A}w(x)=|A|$ and $\sum_{x\in A}w(x)\,x=\sigma(A)$, one has $w(x)=1$ for every $x\in A$ (the only $|A|$-element multiset from $A$ with sum $\sigma(A)$ is $A$ itself), and (ii) doubling is injective on $A$: $x,y\in A$ and $2x=2y$ imply $x=y$. Write $n=|A|$ and $d=n(n-1)/2$ (`pairs n`, a natural-number quotient, exact here), viewed as a real number. All fractions below are real divisions (with Lean's convention $x/0=0$, so every normalized quantity is $0$ when $n\le1$).
--
--   *Exchanges and classes.* For $b,a\in G$, a **full exchange** from $b$ to $a$ (`FullRow`) is a pair $(P,Q)$ of disjoint subsets of $A$ with $|P|=|Q|$ and $2b+\sigma(P)=2a+\sigma(Q)$; its rank is $|P|$ and its type is $t(P,Q)=\mathbf 1[b\in P]+\mathbf 1[a\in Q]\in\{0,1,2\}$ (`rowType`). Write $F_{t,r}(b,a)$ (`fullAt A b a t r`) for the set of full exchanges from $b$ to $a$ of type $t$ and rank $r$. For an ordered pair $(b,a)$ of distinct elements of $A$, its **helpers** $H_{ba}$ (`helpers A b a`) are the $u\in A$ with $2b+u=2c+a$ for some $c\in A$ such that $b,c,u,a$ are pairwise distinct. The **class** of $(b,a)$ (`classTag`) is the pair $(m,j)$ in which the match type $m$ (`matchType`) is $0$ if there are $u,v\in A\setminus\{b,a\}$ with $u\neq v$ and $2b+u=2a+v$ (a proper match), otherwise $1$ if $F_{1,1}(b,a)\neq\emptyset$, otherwise $2$ if $F_{2,1}(b,a)\neq\emptyset$, and otherwise $-1$; and the helper index $j$ (`helpTag`) is $-2$ if $H_{ba}$ and $H_{ab}$ are both nonempty, and $|H_{ba}|+|H_{ab}|$ otherwise. Let $C_{m,j}$ (`classPairs A m j`) be the set of ordered pairs $(b,a)\in A\times A$ with $b\neq a$ and class $(m,j)$, and let $p_{m,j}=|C_{m,j}|/(2d)$ (`classP`; this is the coordinate `frac (profile A) m j`).
--
--   *Admissible higher ranks.* For integers $m,j$ let $\mathrm{Adm}(m,j)$ (`higherRanks n m j`) be the set of pairs $(t,r)$ of natural numbers with $t\le2$, $r\ge2$, $2r+2\le n+t$, and, when $t=0$, also $j\neq-2$, $r\ge\max(j,0)$ and $(m,j)\neq(0,1)$. The class masses (`classMass`, the coordinates $x_{m,j,t,r}$ of `profile A`) are
--   $$x_{m,j,t,r}=\frac{1}{2d\cdot4^{r}}\sum_{(b,a)\in C_{m,j}}|F_{t,r}(b,a)|\quad(r\ge2),\qquad x_{m,j,t,r}=0\quad(r\le1).$$
--   For a natural number $k$ put (`countAt n (profile A) 0 j k`)
--   $$X_k(j)=\sum_{t:\,(t,k)\in\mathrm{Adm}(0,j)}4^{k}\,x_{0,j,t,k}=\frac{1}{2d}\sum_{(b,a)\in C_{0,j}}\ \sum_{t:\,(t,k)\in\mathrm{Adm}(0,j)}|F_{t,k}(b,a)|,$$
--   the normalized number of admissible full exchanges of rank $k$ at pairs of class $(0,j)$.
--
--   *Hypothesis* `Sharp A`: for every finite index set $s$ whose elements are pairs of finite subsets of $G$ (the Lean type `Inventory M`; the index only labels rows), all maps $i\mapsto P_i$ and $i\mapsto Q_i$ from such pairs to finite subsets of $G$, and every $z\in G$, such that the rows form a family at fixed displacement $z$ (`Fixed A s P Q z`), namely for each $i\in s$ the sets $P_i,Q_i\subseteq A$ are disjoint and $\sigma(P_i)-\sigma(Q_i)=z$, and $i\mapsto(P_i,Q_i)$ is injective on $s$, and such that every row is balanced, $|P_i|=|Q_i|$ for all $i\in s$, one has $\#\{i\in s:|P_i|=2\}\le3$, and if moreover $|P_i|\ge2$ for all $i\in s$ then $\sum_{i\in s}2^{-|P_i|-|Q_i|}\le\frac{67}{256}+e-e\,\#\{i\in s:|P_i|=2\}$ for $e\in\{0,\tfrac{3}{512}\}$. (By `sharp_of_board` this holds on every board.)
--
--   **Theorem.** For every integer $j$,
--   $$X_3(j)+2\,X_2(j)\;\le\;(3-j)\,p_{0,j}.$$
--
--   Role: this is the class-averaged form of the inequality $M_3+2M_2\le3-j$ in (E4) (Section 7.2): at a pair with a proper match, stripping the match leaves balanced rows at a fixed nonzero displacement, to which the sharp estimates apply (with a separate argument at $j=1$). It is the `matchThree` row of the exchange profile (`Layout.profile_bounds`), one of the inequalities combined in the exact certificates of Section 9.6 for $6\le n\le99$.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalExchange.match_three` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalExchange/Slope.lean#L41-L52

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

variable [NeZero M] {j : ℤ}

theorem match_three (board : Board A) (sharp : Sharp A) (j : ℤ) :
    countAt A.card (profile A) 0 j 3 + 2*countAt A.card (profile A) 0 j 2 ≤
      (3-(j:ℝ))*frac (profile A) 0 j := by sorry
end
end FormalExchange

end Renneson
