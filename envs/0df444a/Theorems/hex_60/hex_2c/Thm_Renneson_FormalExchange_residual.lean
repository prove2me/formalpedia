-- Prove2me | Theorems.hex_60.hex_2c.Thm_Renneson_FormalExchange_residual
-- name    : Renneson.FormalExchange.residual
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:22:03.757838+00:00
-- url     : https://prove2.me/theorems/602c4c9c-061a-5122-aec3-c7656d8f577e
-- title:
--   Stripping a proper match leaves balanced rows at displacement $2u-2v\neq0$
-- statement:
--   Let $M$ be any natural number and $G=\mathbb Z/M\mathbb Z$ (for $M=0$ this is $\mathbb Z$); for a finite set $X\subseteq G$ write $\sigma(X)=\sum_{x\in X}x$. Let $A\subseteq G$ be a **board** (`Board A`), meaning that (i) $A$ is **valid** (`Valid`), i.e. whenever $w:G\to\mathbb N$ satisfies $\sum_{x\in A}w(x)=|A|$ and $\sum_{x\in A}w(x)\,x=\sigma(A)$, one has $w(x)=1$ for every $x\in A$ (the only $|A|$-element multiset from $A$ with sum $\sigma(A)$ is $A$ itself), and (ii) doubling is injective on $A$: $x,y\in A$ and $2x=2y$ imply $x=y$.
--
--   Let $b,a,u,v\in G$ and assume that $2b+u=2a+v$ is a **proper match** (`ProperRow A b a {u} {v}`): $u,v\in A$, $u,v\notin\{b,a\}$, $u\neq v$ and $2b+u=2a+v$.
--
--   A full exchange from $b$ to $a$ is a pair $(P,Q)$ of disjoint subsets of $A$ with $|P|=|Q|$ and $2b+\sigma(P)=2a+\sigma(Q)$. Let $\mathcal H(b,a)$ (`higher A b a`) be the set of full exchanges from $b$ to $a$ with $|P|\ge2$, and for $(P,Q)\in\mathcal H(b,a)$ put $P'=P\setminus\{v\}$ (`remPos v`) and $Q'=Q\setminus\{u\}$ (`remNeg u`).
--
--   **Theorem** (`Residual A b a u v`). For every $(P,Q)\in\mathcal H(b,a)$,
--   $$P',Q'\subseteq A,\quad P'\cap Q'=\emptyset,\quad |P'|=|Q'|,\quad |P'|+1=|P|,\quad \sigma(P')-\sigma(Q')=2u-2v;$$
--   moreover the map $(P,Q)\mapsto(P',Q')$ is injective on $\mathcal H(b,a)$, $2u-2v\neq0$, and
--   $$\sum_{(P,Q)\in\mathcal H(b,a)}4^{-|P|}\;=\;\frac14\sum_{(P,Q)\in\mathcal H(b,a)}2^{-|P'|-|Q'|}.$$
--
--   In words: every higher exchange contains $v$ in $P$ and $u$ in $Q$ (the singleton positions with reversed signs); removing them yields an injectively indexed family of balanced rows of rank $|P|-1$ at the fixed nonzero displacement $2u-2v$ (a `Fixed` family in Lean), and the total higher mass (`totalHigh A b a`) is one quarter of the total mass of the residual rows, where a row of sizes $(p,q)$ has mass $2^{-p-q}$ (`mass`, computed in $\mathbb Q$ and cast to $\mathbb R$).
--
--   Role: Section 7.2, proof of (E4) for pairs with a proper match ($m=0$): after stripping the reversed singleton positions the rows are balanced of rank $r-1$ at twice the singleton displacement, nonzero by injective doubling. The residual family is then fed to the sharp balanced estimates of Lemma 4.1(i) to obtain $M_2\le1$, $M_3+2M_2\le3-j$ and the mass bound of (E4).
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalExchange.residual` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalExchange/Residual.lean#L23-L49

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

theorem residual (board : Board A) (m : ProperRow A b a {u} {v}) : Residual A b a u v := by sorry
end
end FormalExchange

end Renneson
