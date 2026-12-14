-- Prove2me | Theorems.hex_77.hex_a6.Thm_Renneson_FormalSteps_domains
-- name    : Renneson.FormalSteps.domains
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:22:04.389741+00:00
-- url     : https://prove2.me/theorems/77a6e67a-ad28-55e8-a911-19c65be8d6ba
-- title:
--   Domain packing bound (E11): $\tfrac13(V_2+B_2)+V_3+V_4+V_5+B_3+B_4\le n/d$
-- statement:
--   Let $M\ge 1$ be a natural number (`[NeZero M]`) and let $A\subseteq\mathbb Z/M\mathbb Z$ be a finite set, $n=|A|$. Assume $n\ge2$ and that $A$ is a *board* (`Board A`): $A$ is valid, i.e. whenever $w:\mathbb Z/M\mathbb Z\to\mathbb N$ satisfies $\sum_{a\in A}w(a)=|A|$ and $\sum_{a\in A}w(a)\,a=\sum_{a\in A}a$, then $w(a)=1$ for every $a\in A$; and doubling is injective on $A$, i.e. $x+x=y+y$ with $x,y\in A$ forces $x=y$. Write $D_c=\{b\in A:\ 2b-c\in A\}$ (`domain A c`) and $b_{k+1}=2b_k-c$, $b_0=b$. Assume further: `NoFour A`: there are no $c$ and $b$ with $b,b_1,b_2\in D_c$ for which the four elements $b,b_1,b_2,b_3$ are pairwise distinct (no four consecutive distinct labels at a center). `SixBound A`: $|D_c|\le6$ for every $c$. `Packing A`: every $b\in\mathbb Z/M\mathbb Z$ lies in at most three domains $D_c$ with $|D_c|\ge3$, and $D_c\cap D_{c'}=\emptyset$ whenever $c\ne c'$, $|D_c|\ge4$, $|D_{c'}|\ge3$.
--
--   *Pair classes.* Let $d=n(n-1)/2=\binom n2$ (`pairs n`). For distinct $b,a\in A$, a *full exchange* of $(b,a)$ of rank $r$ is a pair $(P,Q)$ of disjoint $r$-element subsets of $A$ with $2b+\sigma(P)=2a+\sigma(Q)$, where $\sigma$ denotes the sum of the elements; its type is $t=[b\in P]+[a\in Q]$. The match type $\operatorname{mt}(b,a)$ (`matchType`) is $0$ if $2b+u=2a+a'$ for some distinct $u,a'\in A\setminus\{b,a\}$; otherwise it is $1$ if $(b,a)$ has a full exchange of rank $1$ and type $1$; otherwise $2$ if it has one of rank $1$ and type $2$; otherwise $-1$. The helper set is $H_{ba}=\{u\in A:\ 2b+u=2g+a\text{ for some }g\in A\text{ with }b,a,g,u\text{ pairwise distinct}\}$ (`helpers A b a`). The class of $(b,a)$ is $(\operatorname{mt}(b,a),\operatorname{ht}(b,a))$, where the helper tag $\operatorname{ht}(b,a)$ is $-2$ if $H_{ba}$ and $H_{ab}$ are both nonempty and $|H_{ba}|+|H_{ab}|$ otherwise. For integers $m,j$, the profile coordinate $p_{m,j}$ (`frac (profile A) m j`, i.e. `classP A m j`) is the number of ordered pairs $(b,a)$ of distinct elements of $A$ of class $(m,j)$, divided by $2d$ (real division). Write $V_j=p_{-1,j}$ and $B_j=p_{1,j}$.
--
--   The quantity `paid (profile A)` is $\sum_{(m,j)\in\mathcal C}w_j\,p_{m,j}$ over the sixteen classes $\mathcal C=\{(-1,j): j\in\{-2,0,1,2,3,4,5\}\}\cup\{(0,0),(0,1)\}\cup\{(1,j): 0\le j\le4\}\cup\{(2,-2),(2,0)\}$, with weight $w_j=1$ for $j\ge3$, $w_2=1/3$ and $w_j=0$ otherwise.
--
--   **Statement.**
--   $$\frac{V_2+B_2}{3}+V_3+V_4+V_5+B_3+B_4\;\le\;\frac{n}{d}.$$
--
--   Role: this is the first line of (E11): steps with $j\ge3$ helpers live at centers of size at least four, whose domains are disjoint, and steps with $j=2$ at centers of size at least three, each label serving at most three of these, so the weight per input label is at most one. It is the field `domain` of `Layout.profile_bounds` and is also used in `Layout.atTenThree`.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalSteps.domains` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalSteps/Inputs.lean#L69-L78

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

variable [NeZero M] {r : ℕ}

theorem domains (board : Board A) (noFour : NoFour A) (six : SixBound A)
    (p : Packing A) (size : 2 ≤ A.card) :
    paid (profile A) ≤ (A.card:ℝ)/(pairs A.card:ℝ) := by sorry
end
end FormalSteps

end Renneson
