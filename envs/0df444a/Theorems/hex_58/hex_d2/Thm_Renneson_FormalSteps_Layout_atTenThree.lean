-- Prove2me | Theorems.hex_58.hex_d2.Thm_Renneson_FormalSteps_Layout_atTenThree
-- name    : Renneson.FormalSteps.Layout.atTenThree
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:22:00.936025+00:00
-- url     : https://prove2.me/theorems/58d2071d-1629-56a3-b456-2505f716b260
-- title:
--   At $n=10$: $d\,V_2+27H\le30$
-- statement:
--   Let $M\ge 1$ be a natural number (`[NeZero M]`) and let $A\subseteq\mathbb Z/M\mathbb Z$ be a finite set, $n=|A|$. For a center $c\in\mathbb Z/M\mathbb Z$ let $D_c=\{b\in A:\ 2b-c\in A\}$ (`domain A c`), $b_0=b$, $b_{k+1}=2b_k-c$, and $\mathrm{St}_c=\{b\in D_c:\ 2b-c\in D_c\}$ (`starts A c`).
--
--   Assume `Layout A`, which bundles seven conditions: (a) $A$ is a *board* (`Board A`): $A$ is valid, i.e. whenever $w:\mathbb Z/M\mathbb Z\to\mathbb N$ satisfies $\sum_{a\in A}w(a)=|A|$ and $\sum_{a\in A}w(a)\,a=\sum_{a\in A}a$, then $w(a)=1$ for every $a\in A$; and doubling is injective on $A$, i.e. $x+x=y+y$ with $x,y\in A$ forces $x=y$. (b) $n\ge2$. (c) `NoFour A`: there are no $c$ and $b$ with $b,b_1,b_2\in D_c$ for which the four elements $b,b_1,b_2,b_3$ are pairwise distinct (no four consecutive distinct labels at a center). (d) `SixBound A`: $|D_c|\le6$ for every $c$. (e) `FewPaths A`: $|\mathrm{St}_c|\le2$ whenever $|D_c|=6$. (f) `Packing A`: every $b\in\mathbb Z/M\mathbb Z$ lies in at most three domains $D_c$ with $|D_c|\ge3$, and $D_c\cap D_{c'}=\emptyset$ whenever $c\neq c'$, $|D_c|\ge4$ and $|D_{c'}|\ge3$. (g) `Exclusive A`: there are no distinct centers $c\neq c'$ with $|D_c|=6$ and either $|D_{c'}|=6$ and $10\le n\le14$, or $|D_{c'}|=5$ and $10\le n\le12$, or $|D_{c'}|=4$ and $n=10$.
--
--   *Pair classes.* Let $d=n(n-1)/2=\binom n2$ (`pairs n`). For distinct $b,a\in A$, a *full exchange* of $(b,a)$ of rank $r$ is a pair $(P,Q)$ of disjoint $r$-element subsets of $A$ with $2b+\sigma(P)=2a+\sigma(Q)$, where $\sigma$ denotes the sum of the elements; its type is $t=[b\in P]+[a\in Q]$. The match type $\operatorname{mt}(b,a)$ (`matchType`) is $0$ if $2b+u=2a+a'$ for some distinct $u,a'\in A\setminus\{b,a\}$; otherwise it is $1$ if $(b,a)$ has a full exchange of rank $1$ and type $1$; otherwise $2$ if it has one of rank $1$ and type $2$; otherwise $-1$. The helper set is $H_{ba}=\{u\in A:\ 2b+u=2g+a\text{ for some }g\in A\text{ with }b,a,g,u\text{ pairwise distinct}\}$ (`helpers A b a`). The class of $(b,a)$ is $(\operatorname{mt}(b,a),\operatorname{ht}(b,a))$, where the helper tag $\operatorname{ht}(b,a)$ is $-2$ if $H_{ba}$ and $H_{ab}$ are both nonempty and $|H_{ba}|+|H_{ab}|$ otherwise. For integers $m,j$, the profile coordinate $p_{m,j}$ (`frac (profile A) m j`, i.e. `classP A m j`) is the number of ordered pairs $(b,a)$ of distinct elements of $A$ of class $(m,j)$, divided by $2d$ (real division). Write $V_j=p_{-1,j}$, $B_j=p_{1,j}$, $I_6=V_5+2B_4$ (`I6`) and $H=d\,I_6/6$ (`H6 n (profile A)`).
--
--   **Statement.** If $n=10$ (so $d=45$), then
--   $$d\,V_2+27H\;=\;45\,p_{-1,2}+27\cdot\frac{45\,(p_{-1,5}+2p_{1,4})}{6}\;\le\;30.$$
--
--   Role: this is the last inequality of (E12) in the paper. If no center of size six exists then $H=0$ and the bound follows from (E11) (`domains`); if one exists, exclusivity at $n=10$ leaves no center of size four or five and at most one domain of size three, and $H\le1$. It is the field `three` of `Layout.profile_bounds`, used in the finite certificate of Section 9.6 at $n=10$.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalSteps.Layout.atTenThree` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalSteps/Ten.lean#L32-L48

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

variable [NeZero M]
namespace Layout
variable (h : Layout A)
include h

theorem atTenThree (ten : A.card = 10) :
    (pairs A.card:ℝ) * unmatched (profile A) 2 + 27*H6 A.card (profile A) ≤ 30 := by sorry
end Layout
end
end FormalSteps

end Renneson
