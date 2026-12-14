-- Prove2me | Theorems.hex_b7.hex_3a.Thm_Renneson_FormalSteps_degree_at
-- name    : Renneson.FormalSteps.degree_at
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:22:03.756357+00:00
-- url     : https://prove2.me/theorems/b73ae6b4-ca8c-5802-bb30-c9d924ccb451
-- title:
--   A step with $j\ge2$ helpers: match type and helper count from its position at the center
-- statement:
--   Let $M$ be any natural number (for $M=0$, $\mathbb Z/0\mathbb Z=\mathbb Z$) and let $A\subseteq\mathbb Z/M\mathbb Z$ be a finite set. Assume that $A$ is a *board* (`Board A`): $A$ is valid, i.e. whenever $w:\mathbb Z/M\mathbb Z\to\mathbb N$ satisfies $\sum_{a\in A}w(a)=|A|$ and $\sum_{a\in A}w(a)\,a=\sum_{a\in A}a$, then $w(a)=1$ for every $a\in A$; and doubling is injective on $A$, i.e. $x+x=y+y$ with $x,y\in A$ forces $x=y$. Let $b,c\in\mathbb Z/M\mathbb Z$, let $m$ be an integer and $j\ge2$ a natural number.
--
--   For $c\in\mathbb Z/M\mathbb Z$ the domain of the center $c$ is $D_c=\{b\in A:\ 2b-c\in A\}$ (`domain A c`); each $b\in D_c$ is regarded as an arrow (step) $b\to 2b-c$ at $c$, and $|D_c|$ is the size of the center. Put $b_0=b$, $b_{k+1}=2b_k-c$. The arrows followed by another arrow form $\mathrm{St}_c=\{b\in D_c:\ 2b-c\in D_c\}$ (`starts A c`), and the arrows preceded by another arrow form $\mathrm{En}_c=\{2b-c:\ b\in\mathrm{St}_c\}$ (`ends A c`).
--
--   *Match type and helpers.* For $b,a\in A$, a full exchange of $(b,a)$ of rank $r$ is a pair $(P,Q)$ of disjoint $r$-subsets of $A$ with $2b+\sigma(P)=2a+\sigma(Q)$ ($\sigma$ = sum of the elements), of type $[b\in P]+[a\in Q]$. The match type $\operatorname{mt}(b,a)$ (`matchType`) is $0$ if $2b+u=2a+a'$ for some distinct $u,a'\in A\setminus\{b,a\}$; otherwise $1$ if there is a full exchange of rank $1$ and type $1$; otherwise $2$ if there is one of rank $1$ and type $2$; otherwise $-1$. The helper set is $H_{ba}=\{u\in A:\ 2b+u=2g+a\text{ for some }g\in A\text{ with }b,a,g,u\text{ pairwise distinct}\}$ (`helpers A b a`). The section (`sectionAt A c m j`) is $\Sigma_c(m,j)=\{b\in D_c:\ 2b-c\ne b,\ \operatorname{mt}(b,2b-c)=m,\ |H_{b,2b-c}|=j\}$, and `skipped A c b` is $1+[b\in\mathrm{St}_c]+[b\in\mathrm{En}_c]$.
--
--   **Statement.**
--   $$b\in\Sigma_c(m,j)\iff b\in D_c,\quad m=\begin{cases}1,& b\in\mathrm{St}_c,\\-1,& b\notin\mathrm{St}_c,\end{cases}\quad\text{and}\quad j+1+[b\in\mathrm{St}_c]+[b\in\mathrm{En}_c]=|D_c|.$$
--   In words: for $j\ge2$, a step $b\to2b-c$ at $c$ has match type $m$ and exactly $j$ helpers precisely when $m$ is $1$ or $-1$ according as the step is followed by another step at $c$ or not, and $j$ is the number of arrows at $c$ other than the step itself, its successor (if any) and its predecessor (if any).
--
--   Role: this formalizes the case analysis of Section 7.4 (an isolated arrow has $j=r-1$ helpers, the first and last steps of a two-arrow path have $j=r-2$; for $j\ge2$ a match exists exactly when there is a following step and then has type one). It is used to decompose the sections $\Sigma_c(-1,j)$ and $\Sigma_c(1,j)$ into isolated, initial, final and middle arrows, giving `unmatched_count` and its matched analogue.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalSteps.degree_at` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalSteps/Degree.lean#L73-L91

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
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02

namespace Renneson

namespace FormalSteps

open Finset FormalLayers FormalCenters FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v x y z : ZMod M}

variable {m : ℤ} {j : ℕ}

theorem degree_at (board : Board A) (big : 2 ≤ j) :
    b ∈ sectionAt A c m j ↔ b ∈ domain A c ∧
      (if b ∈ starts A c then (1:ℤ) else -1) = m ∧ j + skipped A c b = (domain A c).card := by sorry
end
end FormalSteps

end Renneson
