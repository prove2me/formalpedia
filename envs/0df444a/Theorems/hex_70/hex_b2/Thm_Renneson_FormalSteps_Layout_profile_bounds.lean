-- Prove2me | Theorems.hex_70.hex_b2.Thm_Renneson_FormalSteps_Layout_profile_bounds
-- name    : Renneson.FormalSteps.Layout.profile_bounds
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:22:01.009011+00:00
-- url     : https://prove2.me/theorems/70b2e7aa-0282-5a57-ba92-348a2fa6d63e
-- title:
--   The exchange profile of a set with the center layout satisfies (E2)–(E12)
-- statement:
--   Let $M\ge 1$ be a natural number (`[NeZero M]`) and let $A\subseteq\mathbb Z/M\mathbb Z$ be a finite set, $n=|A|$. For a center $c\in\mathbb Z/M\mathbb Z$ let $D_c=\{b\in A:\ 2b-c\in A\}$ (`domain A c`), $b_0=b$, $b_{k+1}=2b_k-c$, and $\mathrm{St}_c=\{b\in D_c:\ 2b-c\in D_c\}$ (`starts A c`).
--
--   Assume `Layout A`, which bundles seven conditions: (a) $A$ is a *board* (`Board A`): $A$ is valid, i.e. whenever $w:\mathbb Z/M\mathbb Z\to\mathbb N$ satisfies $\sum_{a\in A}w(a)=|A|$ and $\sum_{a\in A}w(a)\,a=\sum_{a\in A}a$, then $w(a)=1$ for every $a\in A$; and doubling is injective on $A$, i.e. $x+x=y+y$ with $x,y\in A$ forces $x=y$. (b) $n\ge2$. (c) `NoFour A`: there are no $c$ and $b$ with $b,b_1,b_2\in D_c$ for which the four elements $b,b_1,b_2,b_3$ are pairwise distinct (no four consecutive distinct labels at a center). (d) `SixBound A`: $|D_c|\le6$ for every $c$. (e) `FewPaths A`: $|\mathrm{St}_c|\le2$ whenever $|D_c|=6$. (f) `Packing A`: every $b\in\mathbb Z/M\mathbb Z$ lies in at most three domains $D_c$ with $|D_c|\ge3$, and $D_c\cap D_{c'}=\emptyset$ whenever $c\neq c'$, $|D_c|\ge4$ and $|D_{c'}|\ge3$. (g) `Exclusive A`: there are no distinct centers $c\neq c'$ with $|D_c|=6$ and either $|D_{c'}|=6$ and $10\le n\le14$, or $|D_{c'}|=5$ and $10\le n\le12$, or $|D_{c'}|=4$ and $n=10$.
--
--   *Profile* (`profile A`). Let $d=n(n-1)/2=\binom n2$ (`pairs n`). For distinct $b,a\in A$, a *full exchange* of $(b,a)$ of rank $r$ is a pair $(P,Q)$ of disjoint $r$-element subsets of $A$ with $2b+\sigma(P)=2a+\sigma(Q)$, where $\sigma$ denotes the sum of the elements; its type is $t=[b\in P]+[a\in Q]$. The match type $\operatorname{mt}(b,a)$ (`matchType`) is $0$ if $2b+u=2a+a'$ for some distinct $u,a'\in A\setminus\{b,a\}$; otherwise it is $1$ if $(b,a)$ has a full exchange of rank $1$ and type $1$; otherwise $2$ if it has one of rank $1$ and type $2$; otherwise $-1$. The helper set is $H_{ba}=\{u\in A:\ 2b+u=2g+a\text{ for some }g\in A\text{ with }b,a,g,u\text{ pairwise distinct}\}$ (`helpers A b a`). The class of $(b,a)$ is $(\operatorname{mt}(b,a),\operatorname{ht}(b,a))$, where the helper tag $\operatorname{ht}(b,a)$ is $-2$ if $H_{ba}$ and $H_{ab}$ are both nonempty and $|H_{ba}|+|H_{ab}|$ otherwise. For integers $m,j$, the profile coordinate $p_{m,j}$ (`frac (profile A) m j`, i.e. `classP A m j`) is the number of ordered pairs $(b,a)$ of distinct elements of $A$ of class $(m,j)$, divided by $2d$ (real division). For $(b,a)$ and $t,r\in\mathbb N$ let $N_{t,r}(b,a)$ be the number of full exchanges of $(b,a)$ of type $t$ and rank $r$. The coordinates are: $p_{m,j}$ as above ($m,j\in\mathbb Z$); $x_{m,j,t,r}$ (`.mass m j t r`) equal to $0$ if $r<2$ and to $\frac{1}{2d\,4^r}\sum N_{t,r}(b,a)$ over ordered pairs of class $(m,j)$ if $r\ge2$; $R_{t,r}$ (`.exchange t r`) equal to $\frac{1}{2d\,4^r}\sum N_{t,r}(b,a)$ over all ordered pairs of distinct elements; and $T$ (`.tri`) equal to $\frac1d\sum_{c:\,|D_c|=5}|\mathrm{Tri}_c|$, where $\mathrm{Tri}_c=\{b\in D_c:\ b_1\in D_c,\ b_2\in D_c,\ b_3=b,\ b_1\neq b\}$ (`triangles A c`) is the set of arrows at $c$ lying on a cycle of length three. Write $V_j=p_{-1,j}$, $B_j=p_{1,j}$, $I_4'=V_3-B_3+2(B_2-T)$, $I_5=V_4-B_4+2B_3+T$, $I_6=V_5+2B_4$, $H=dI_6/6$.
--
--   *Index sets.* $\mathcal C$ (`classes`) is the set of sixteen classes $(-1,j)$ for $j\in\{-2,0,1,2,3,4,5\}$, $(0,0),(0,1)$, $(1,j)$ for $0\le j\le4$, and $(2,-2),(2,0)$; $\mathcal C^-$ (`higherClasses`) consists of those with $m\le0$. Let $\mathcal R=\{(t,r):\ t\in\{0,1,2\},\ 1\le r\le\lfloor(n+t-2)/2\rfloor\}$ (`ranks n`) and let $\mathcal R(m,j)$ (`higherRanks`) be the set of $(t,r)\in\mathcal R$ with $r\ge2$ and either $t\neq0$ or ($j\ne-2$, $r\ge\max(j,0)$ and $(m,j)\ne(0,1)$). For a weight $f(t,r)$ put $W_{m,j}[f]=\sum_{(t,r)\in\mathcal R(m,j)}f(t,r)\,x_{m,j,t,r}$, and set $F_{m,j}=W_{m,j}[1]$, $F^{\mathrm{prop}}_{m,j}=W_{m,j}[\,[t=0]\,]$, $M_{m,j,i}=W_{m,j}[\,4^i[r=i]\,]$; let $L_1=9/64$ and $L_j=2^{-(\max(j,0)+2)}$ for $j\ne1$.
--
--   **Statement.** The profile of $A$ is an exchange profile of size $n$ (`ExchangeProfile n (profile A)`):
--   $$x=\bigl(p_{m,j},\ x_{m,j,t,r},\ R_{t,r},\ T\bigr)\ \text{ satisfies every condition below, with } d=\tbinom n2.$$
--
--   - Ranges and rank identity: $0\le p_{m,j},\,x_{m,j,t,r},\,R_{t,r},\,T\le1$ for all $m,j\in\mathbb Z$ and $t,r\in\mathbb N$; for $(t,r)\in\mathcal R$, $R_{t,1}=\frac14\sum_{(t,j)\in\mathcal C}p_{t,j}$ and, for $r\ge2$, $R_{t,r}=\sum_{(m,j)\in\mathcal C^-,\ (t,r)\in\mathcal R(m,j)}x_{m,j,t,r}$.
--   - (E2) $\sum_{\mathcal C}p_{m,j}=1$; $\ \sum_{\mathcal C}|j|\,p_{m,j}=2\sum_{(0,j)\in\mathcal C}p_{0,j}$; $\ d\,(p_{2,-2}+p_{2,0})\le1$.
--   - (E3) for $(m,j)\in\mathcal C^-$ and $\eta=[m=0]$: $\sum_{(t,r)\in\mathcal R(m,j)}4^r\binom{2r-t-2\eta}{r-\eta-[t=2]}^{-1}x_{m,j,t,r}\le p_{m,j}$.
--   - (E4) for $j\in\{0,1\}$ and $e\in\{0,\tfrac{3}{512}\}$: $M_{0,j,2}\le p_{0,j}$; $\ M_{0,j,3}+2M_{0,j,2}\le(3-j)\,p_{0,j}$; $\ F_{0,j}\le\frac{67/256+e}{4}\,p_{0,j}-\frac e4M_{0,j,3}+\bigl(\frac1{12}-\frac{67}{1024}\bigr)M_{0,j,2}$.
--   - (E5) for $(-1,j)\in\mathcal C$ and $e\in\{0,\tfrac3{512}\}$: $M_{-1,j,2}\le\gamma_jV_j$ with $\gamma_j=2$ for $j\ge3$ and $\gamma_j=3$ otherwise; $\ F_{-1,j}\le(\frac{67}{256}+e)V_j-e\,M_{-1,j,2}$.
--   - (E6) for $1\le j\le5$: $F^{\mathrm{prop}}_{-1,j}\le L_jV_j$; $\ \sum_{(0,r)\in\mathcal R(-1,j)}4^r\binom{2r-j}{r}^{-1}x_{-1,j,0,r}\le V_j$.
--   - (E7) for $2\le j\le5$: $\sum_{(t,r)\in\mathcal R(-1,j),\ t=2\text{ or }r<j}x_{-1,j,t,r}\le\frac9{64}V_j$; $\ F_{-1,j}\le(\frac9{64}+L_j)V_j$.
--   - (E8) $2M_{0,1,2}\le p_{0,1}+p_{1,1}+2/d$.
--   - (E9) $T\le B_2$; $\ 2T\le3(V_4-B_4)$; $\ 2^{j+2}F^{\mathrm{prop}}_{-1,j}\le V_j-B_j+[j=2]\,T$ for $2\le j\le4$.
--   - (E11) $\frac{V_2+B_2}3+V_3+V_4+V_5+B_3+B_4\le\frac nd$; $\ I_5\le\frac{5\lfloor n/5\rfloor}d$; $\ I_6\le\frac{6\lfloor n/6\rfloor}d$; $\ n\le13\Rightarrow d\,(I_5/5+I_6/6)\le\lfloor n/5\rfloor$.
--   - (E12) $n\le7\Rightarrow3(V_4-B_4)-2T+B_3\le0$; $\ n\le9\Rightarrow I_6\le0$; $\ n\le14\Rightarrow H\le1$; $\ n\le12\Rightarrow dI_5/5+\lfloor n/5\rfloor H\le\lfloor n/5\rfloor$; $\ 10\le n\le12\Rightarrow(12-n)H\le dB_4\le2H$; $\ n=10\Rightarrow dI_4'+8H\le8$ and $dV_2+27H\le30$.
--
--   Role: this is the bridge from the combinatorics of Sections 5–7 to the finite linear system of Section 9.6. Together with `Layout.tails` it is the input of the exact certificate at each size $6\le n\le99$, used in the formal proof that a non-basic valid set must contain two simultaneous large centers, which Lemma 6.2 excludes.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalSteps.Layout.profile_bounds` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalSteps/Profile.lean#L16-L50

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

theorem Layout.profile_bounds (h : Layout A) : ExchangeProfile A.card (profile A) := by sorry
end
end FormalSteps

end Renneson
