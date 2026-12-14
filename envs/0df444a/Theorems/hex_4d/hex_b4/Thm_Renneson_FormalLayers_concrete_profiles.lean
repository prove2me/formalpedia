-- Prove2me | Theorems.hex_4d.hex_b4.Thm_Renneson_FormalLayers_concrete_profiles
-- name    : Renneson.FormalLayers.concrete_profiles
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:21:57.329765+00:00
-- url     : https://prove2.me/theorems/4db47246-624b-5e74-bb42-717ff33537da
-- title:
--   A counterexample's statistics satisfy the exchange, length and tail profiles
-- statement:
--   Let $M\ge1$ be an integer (`[NeZero M]`) and $A\subseteq\mathbb{Z}/M\mathbb{Z}$ a finite set with $n=|A|$ and element sum $\sigma(A)$; put $N=2^n$, $d=\binom n2$, $s_c(b)=2b-c$ and $D_c=\{b\in A:\ s_c(b)\in A\}$ (the domain of the center $c$). Assume $A$ is *valid* (`Valid`): whenever multiplicities $m(a)\in\mathbb{Z}_{\ge0}$ $(a\in A)$ satisfy $\sum_{a\in A}m(a)=n$ and $\sum_{a\in A}m(a)\,a=\sigma(A)$, then $m(a)=1$ for every $a\in A$ (the only $n$-element multiset of elements of $A$ with sum $\sigma(A)$ is $A$ itself); and doubling is injective on $A$: $x+x=y+y$ with $x,y\in A$ forces $x=y$. These two conditions together are the hypothesis `Board A`. Assume also $n\ge6$ and $M<2^n$.
--
--   Let $\pi$ (`FormalExchange.profile A`) be the real vector on the variable set `Var` with: $p_{m,j}$ = the fraction of the $2d$ ordered pairs $(b,a)$ of distinct labels lying in class $(m,j)$ (Section 7.1: $m$ is the type of the rank-one exchange of the pair, or $-1$ if there is none; $j$ is its number of helpers $|H_{ba}|+|H_{ab}|$, or $-2$ if both helper sets are nonempty); $x_{m,j,t,r}$ = for $r\ge2$, the number of full exchanges $2b+\sigma(P)=2a+\sigma(Q)$ of type $t$ and rank $r$ over the pairs of class $(m,j)$, divided by $2d\,4^r$ (and $0$ for $r\le1$); $R_{t,r}$ = the same count over all ordered pairs, divided by $2d\,4^r$; $T$ = $\frac1d\sum_{c:\,|D_c|=5}$ (number of labels of $D_c$ lying on a three-cycle of arrows $b\to s_c(b)\to s_c^2(b)\to b$); all other coordinates $0$.
--
--   Hypotheses on $\pi$:
--   - (he) $\pi$ satisfies the exchange profile described below;
--   - (ht) (`TailCenters A π`): (i) if $n=7$ and $T>0$, then $21T\le3$ and some center $c$ has $|D_c|=5$, exactly three labels on three-cycles, and every $b\in D_c$ with $s_c(b)\in D_c$ lies on that three-cycle; (ii) if $n\in\{10,12\}$ and $H>0$, where $H=d\,(p_{-1,5}+2p_{1,4})/6$, then some center $c$ has $|D_c|=6$, no $b$ with $b,s_c(b),s_c^2(b)\in D_c$, exactly $d\,p_{1,4}$ inputs $b\in D_c$ with $s_c(b)\in D_c$, and $H=1$.
--
--   **Conclusion.** Let $y$ (`withLayers A π`) agree with $\pi$ except that $U_s,Z_{s,i,j},v_{s,i},q_k,R_{t,r}$ are the length-layer statistics of $A$ of Section 9 (repeated sums, plain/triple pivot counts, unused labels and exchange masses, as in `concrete_lengths`). Then
--   $$y\ \text{satisfies the exchange profile, the length profile and the tail profile for } n .$$
--
--   The *exchange profile* (`ExchangeProfile n`, the inequalities of Section 7) involves only the coordinates $p_{m,j}$ (fractions of label pairs in the sixteen helper/match classes $(m,j)$ of Section 7.1), $x_{m,j,t,r}$ (higher exchange masses within a class), $R_{t,r}$ and $T$. It requires: all of them lie in $[0,1]$; the rank identities $R_{t,1}=\frac14\sum_j p_{t,j}$ and, for $r\ge2$, $R_{t,r}=\sum x_{m,j,t,r}$ over the classes with $m\le0$ admitting rank $(t,r)$; the class relations (E2) $\sum p_{m,j}=1$, $\sum|j|\,p_{m,j}=2\sum_j p_{0,j}$, $d\,(p_{2,-2}+p_{2,0})\le1$; the separation, match and missing-match mass bounds (E3)–(E7) (with $B=67/256$ and $e\in\{0,3/512\}$); the sibling bound (E8); the triangle-step bounds (E9), e.g. $T\le B_2$ and $2T\le3(V_4-B_4)$; the domain counts (E11) and the size-dependent restrictions (E12) for $n\le14$, written with $I_5=V_4-B_4+2B_3+T$, $I_6=V_5+2B_4$ and $I_4'=V_3-B_3+2(B_2-T)$; here $V_j=p_{-1,j}$ and $B_j=p_{1,j}$.
--
--   The *length profile* (`LengthProfile n`) consists of the following constraints on $U,Z,v,q,R$. Index ranges (Section 9.6): $\ell=\max(2,\lfloor n/2\rfloor-u)$ with $u=5$ for $n\le45$, $u=10$ for $46\le n\le80$ and $u=13$ for $n\ge81$; $h=\lfloor(n+1)/2\rfloor+1$; for a length $s$ let $X_s=\{(i,j)\in\mathbb{Z}_{\ge0}^2:\ i\le n-s+1,\ 0<i+j\le n\}$ for $s\ne2$ and $X_2=\{(1,0)\}$, and let all sums over $(i,j)$ run over $X_s$; exchange indices $(t,r)$ run over $t\in\{0,1,2\}$, $r\ge1$, $2r+2\le n+t$. Write $N=2^n$ and $d=\binom n2$.
--
--   - (bounds) every coordinate $U_s$, $Z_{s,i,j}$, $v_{s,i}$, $q_k$ (all indices) lies in $[0,1]$;
--   - (L1) $U_s+U_{n-s}+\bigl(\binom ns+1\bigr)/N\le1$ for $\ell\le s\le n-s\le h$, and $2U_s+\bigl(\binom ns+2\bigr)/N\le1$ for $\ell\le s\le h$ with $2s=n$;
--   - (pivot moments, $\ell\le s\le h$) $\sum Z_{s,i,j}\le U_s$, $\ \sum i\,Z_{s,i,j}=n\binom{n-1}{s-2}/N$, $\ \sum j\,Z_{s,i,j}=\tau_s/N$ with $\tau_2=0$ and $\tau_s=n\binom{n-1}{s-3}$ for $s\ge3$, and, for $\iota=0,1,2$, the second moments (L2)
--   $$\sum f_\iota(i,j)\,Z_{s,i,j}=\frac dN\sum_{t,r}4^r\rho_{s,t,r,\iota}\,R_{t,r},$$
--   where $f_0=\binom i2$, $f_1=ij$, $f_2=\binom j2$, and $\rho_{s,t,r,\iota}=\binom{2-t}{\iota-t}\binom{n+t-2-2r}{s+t-r-\iota-2}$ if $t\le\iota$ and $r+\iota+2\le s+t$, and $\rho_{s,t,r,\iota}=0$ otherwise;
--   - (L3), (L4) for $\ell<s\le h$ and $1\le i\le n-s+1$:
--   $$n\,v_{s,i}\le\sum_{j}\bigl(n-i-(s-2)-[i+j\ge2]\bigr)Z_{s,i,j},\qquad U_{s-1}+\frac{\binom{n-1}{s-2}}{N}+\sum_{i=1}^{n-s+1}v_{s,i}\le U_s,\qquad n\sum_{i=1}^{n-s+1}i\,v_{s,i}=\frac{n\binom{n-1}{s-2}(n-s+1)}{N}\,q_{s-1};$$
--   - (L5), (L6) with $e_{k,r}=4^r\binom{n-2r-2}{k-r-1}\binom{n-2}{k-1}^{-1}R_{0,r}$ for $r+1\le k\le n-r-1$ and $e_{k,r}=0$ otherwise (sums over $r\ge1$, $2r+2\le n$):
--   $$q_k+q_{n-k}+\sum_r e_{k,r}\ge1\quad(\ell\le k\le n/2),\qquad (k-1)\,q_k+\sum_r r\,e_{k,r}\le(k-1)\,q_{k-1}\quad(\ell<k\le n-\ell).$$
--
--   With $L_s(a,b)=\sum_{(i,j)\in X_s,\ i\ge a,\ j\ge b}Z_{s,i,j}$ (`tailFreq`), $B_4=p_{1,4}$ and $H=d\,(p_{-1,5}+2p_{1,4})/6$, the *tail profile* (`TailProfile n`, Section 9.5) requires: for $n=7$, $21T/N\le L_4(3,0)$ and $7T/N\le L_4(0,3)$; for $n=10$, $4H/N\le L_5(4,0)$, $10H/N\le L_5(3,1)$ and $8H/N\le L_6(4,0)$; for $n=12$, $(36H-10\,d\,B_4)/N\le L_6(4,0)$; and nothing for other $n$.
--
--   Since $y$ and $\pi$ agree on $p$, $x$, $R$ and $T$, the exchange part is inherited from (he); the length part is `concrete_lengths`; the tail part follows from (ht) by counting the subsets of the paths at the exceptional centers.
--
--   Role: this is the statement that a hypothetical counterexample with $6\le n$ produces a feasible point of the finite linear system of Section 9.6. Its output feeds `profiles_feasible` and then the per-size certificates (L7), giving the contradiction `no_small` for $6\le n\le99$. The hypotheses (he) and (ht) are derived from the structural results of Sections 5–7 (in the formal proof, under the assumption that no pair of centers as in Lemma 6.2 exists).
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalLayers.concrete_profiles` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalLayers/Concrete.lean#L133-L141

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
import Mathlib.Data.Nat.Choose.Central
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

namespace FormalLayers
open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {x : Var → ℝ}

theorem concrete_profiles (board : Board A) (hn : 6 ≤ A.card) (hm : M < 2^A.card)
    (he : ExchangeProfile A.card (FormalExchange.profile A))
    (ht : TailCenters A (FormalExchange.profile A)) :
    let y := withLayers A (FormalExchange.profile A)
    ExchangeProfile A.card y ∧ LengthProfile A.card y ∧ TailProfile A.card y := by sorry
end
end FormalLayers

end Renneson
