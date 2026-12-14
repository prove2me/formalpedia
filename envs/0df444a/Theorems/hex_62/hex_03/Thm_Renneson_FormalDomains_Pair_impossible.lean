-- Prove2me | Theorems.hex_62.hex_03.Thm_Renneson_FormalDomains_Pair_impossible
-- name    : Renneson.FormalDomains.Pair.impossible
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:22:03.621257+00:00
-- url     : https://prove2.me/theorems/620344dc-3e97-5cb2-8b10-11697c67e61e
-- title:
--   Domains of sizes $\ge4$ and $\ge3$ cannot share a label (normalized form)
-- statement:
--   Let $M\ge1$ be an integer (`[NeZero M]`), $A\subseteq\mathbb{Z}/M\mathbb{Z}$ a finite set with $n=|A|$ and element sum $\sigma(A)$, and $v,z\in\mathbb{Z}/M\mathbb{Z}$. For a center $c$ let $D_c=\{b\in A:\ 2b-c\in A\}$ (`domain A c`); in particular $D_{-w}=\{b\in A:\ 2b+w\in A\}$.
--
--   The hypothesis `Pair A v z` means that $v\neq z$ and both $w=v$ and $w=z$ are *active* (`Active A w`):
--   - $A$ is *valid* (`Valid`): whenever multiplicities $m(a)\in\mathbb{Z}_{\ge0}$ $(a\in A)$ satisfy $\sum_{a\in A}m(a)=n$ and $\sum_{a\in A}m(a)\,a=\sigma(A)$, then $m(a)=1$ for every $a\in A$ (the only $n$-element multiset of elements of $A$ with sum $\sigma(A)$ is $A$ itself); and doubling is injective on $A$: $x+x=y+y$ with $x,y\in A$ forces $x=y$. These two conditions together are the hypothesis `Board A`.
--   - $0\in D_{-w}$, that is, $0\in A$ and $w\in A$;
--   - $|D_{-w}|\ge3$.
--
--   Assume moreover $M<2^n$ and $|D_{-v}|\ge4$. Then these hypotheses are contradictory:
--   $$0\in D_{-v}\cap D_{-z},\qquad v\neq z,\qquad |D_{-v}|\ge4,\qquad |D_{-z}|\ge3,\qquad M<2^{n}\qquad\Longrightarrow\qquad\text{False}.$$
--   In words: two distinct centers $-v$ and $-z$ whose domains share the label $0$ cannot have domains of sizes at least four and at least three, respectively.
--
--   Since translating $A$ preserves validity, injectivity of doubling and the sizes of domains, this is equivalent to the second assertion of Lemma 6.1: a domain of size at least four is disjoint from every other domain of size at least three. The normalization (shared input at $0$, centers $-v,-z$ with $v,z\in A$) is that of Section 6.2.
--
--   Role: the proof is the packing argument of Sections 6.2–6.3 (the inequality (D1) with the self and cross intersection bounds (D2)–(D4)), split by whether $3v$ and $3z$ lie in $A$. Formally it is applied after translating a shared label to $0$ to prove `disjoint_domains`; this disjointness feeds the domain counts (E11) of Section 7.4 and the case $t=4$, $n=10$ of Lemma 6.2.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `FormalDomains.Pair.impossible` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalDomains/Packing.lean#L114-L123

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

namespace FormalDomains
open Finset FormalExchange FormalCenters
open FormalCuts hiding step total
open Research.Modulus Research.Modulus.SignedRows
noncomputable section

variable {M : ℕ} {A : Finset (ZMod M)} {v z : ZMod M}

section
variable {ι : Type*} [DecidableEq ι] {X Y : Finset ι}

end

namespace Pair

variable [NeZero M]

theorem impossible (h : Pair A v z) (short : M < 2^A.card)
    (big : 4 ≤ (domain A (-v)).card) : False := by sorry
end Pair
end
end FormalDomains

end Renneson
