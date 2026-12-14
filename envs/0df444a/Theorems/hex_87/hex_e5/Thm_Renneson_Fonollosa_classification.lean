-- Prove2me | Theorems.hex_87.hex_e5.Thm_Renneson_Fonollosa_classification
-- name    : Renneson.Fonollosa.classification
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T19:30:06.255125+00:00
-- url     : https://prove2.me/theorems/87e59107-6d4b-5c13-b1eb-3b4918a0da48
-- title:
--   Classification of valid sets below $2^n$ for $n\ge 6$
-- statement:
--   Let $M\ge 1$ and let $A\subseteq\mathbb{Z}/M\mathbb{Z}$ be a finite set with $n=|A|\ge 6$ elements and $M<2^n$. A finite set $A\subseteq\mathbb{Z}/M\mathbb{Z}$ with $n=|A|$ elements is *valid* (`Valid`) if for every $m:\mathbb{Z}/M\mathbb{Z}\to\mathbb{Z}_{\ge 0}$ with $\sum_{a\in A}m(a)=n$ and $\sum_{a\in A}m(a)\,a=\sum_{a\in A}a$ one has $m(a)=1$ for all $a\in A$ (here $m(a)\,a$ is the $m(a)$-fold sum); that is, $A$ itself is the only multiset of $n$ elements of $A$ with the sum of $A$. The set $A$ is *affinely equivalent* to $B$ (`AffineEquivalent A B`, written $A\sim B$) if there are $u,v\in\mathbb{Z}/M\mathbb{Z}$ with $u$ a unit and $\{ux+v : x\in A\}=B$. The set $A$ has *binary form* (`BinaryForm A`) if there is $j<n$ with $M+2^j=2^n$, $2^j\le n$ and $A\sim B_n$, where $B_n=\{2^i : 0\le i<n\}$ read in $\mathbb{Z}/M\mathbb{Z}$ (`binaryCoins n M`). The set $A$ is the *even exception* (`EvenException A`) if $n$ is even, $M=2h$ for a natural number $h$ with $h+1=2^{n-1}$, and $A\sim E_n=\{h\}\cup\{2^i : 1\le i\le n-1\}$ (the set `insert h (evenCycle (n-1) M)`, where `evenCycle r M` is the image of `binaryCoins r M` under doubling).
--
--   **Theorem.** Under these hypotheses,
--
--   $$A\ \text{is valid}\iff \mathrm{BinaryForm}(A)\ \lor\ \mathrm{EvenException}(A).$$
--
--   In words: up to multiplication by a unit and a translation, the valid $n$-sets below $2^n$ are exactly the binary sets $\{1,2,\dots,2^{n-1}\}$ at moduli $2^n-2^j$ with $2^j\le n$, together with the even exception $\{2^{n-1}-1,2,4,\dots,2^{n-1}\}$ at modulus $2^n-2$ for even $n$.
--
--   Role: the classification theorem of the paper. It combines the base theorem for injective doubling (`Fonollosa.injective_classification`, Theorem 2.1) with the antipodal projection and lifting of Section 2 (`Research.Modulus.classified_lift`) and the small-case reduction (`Research.Modulus.smallReduction_proved`). It yields the spectrum (Theorem 1.2) for $n\ge 6$.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `Fonollosa.classification` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/Fonollosa.lean#L32-L36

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
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_4b.hex_79.Def_RennesonMinModulusDefs03

namespace Renneson

namespace Fonollosa

open Finset Research.Modulus Research.Modulus.SignedRows
open FormalCenters FormalExchange FormalSteps

theorem classification {M : ℕ} {A : Finset (ZMod M)}
    (pos : 0 < M) (hn : 6 ≤ A.card) (short : M < 2^A.card) :
    Valid A ↔ BinaryForm A ∨ EvenException A := by sorry
end Fonollosa

end Renneson
