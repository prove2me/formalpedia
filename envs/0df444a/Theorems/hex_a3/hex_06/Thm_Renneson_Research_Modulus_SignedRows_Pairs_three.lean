-- Prove2me | Theorems.hex_a3.hex_06.Thm_Renneson_Research_Modulus_SignedRows_Pairs_three
-- name    : Renneson.Research.Modulus.SignedRows.Pairs.three
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:22:04.561592+00:00
-- url     : https://prove2.me/theorems/a306c784-8433-5018-8771-00519fb0b55f
-- title:
--   Three rank-two rows leave higher-rank mass at most $1/16$
-- statement:
--   Let $N\ge 1$ be an integer (`NeZero N`), $A\subseteq\mathbb{Z}/N\mathbb{Z}$ a finite set, $\iota$ an index type, $P,Q:\iota\to$ finite subsets of $\mathbb{Z}/N\mathbb{Z}$, and $z\in\mathbb{Z}/N\mathbb{Z}$. Index $i$ stands for the signed row $P_i-Q_i$, and $\sigma(X)=\sum_{x\in X}x$. Let $s,t\subseteq\iota$ be finite. Assume:
--
--   - `Pairs A s P Q z`: the rows indexed by $s$ satisfy `Fixed A s P Q z` (defined below), `Board A` holds, and $|P_i|=|Q_i|=2$ for all $i\in s$;
--   - `High A t P Q z`: the rows indexed by $t$ satisfy `Fixed A t P Q z` with the same $z$, `Board A` holds, and $|P_j|=|Q_j|\ge 3$ for all $j\in t$;
--   - each rank-two row crosses each higher row in both directions (`Meets`): for all $i\in s$ and $j\in t$, $P_i\cap Q_j\ne\emptyset$ and $Q_i\cap P_j\ne\emptyset$;
--   - there are at least three rank-two rows: $|s|\ge 3$.
--
--   Here, for a finite $r\subseteq\iota$, `Fixed A r P Q z` means: for every $i\in r$, $P_i\subseteq A$, $Q_i\subseteq A$, $P_i\cap Q_i=\emptyset$ and $\sigma(P_i)-\sigma(Q_i)=z$ (the displacement, `disp`), and $(P_i,Q_i)=(P_j,Q_j)$ with $i,j\in r$ implies $i=j$; so $r$ indexes distinct signed rows on $A$ with common displacement $z$. Further, `Board A` means that doubling is injective on $A$ ($x+x=y+y$ with $x,y\in A$ implies $x=y$), and $A$ is *valid* (`Valid`): for every $m:\mathbb{Z}/N\mathbb{Z}\to\mathbb{Z}_{\ge 0}$ with $\sum_{x\in A}m(x)=|A|$ and $\sum_{x\in A}m(x)\,x=\sum_{x\in A}x$ one has $m(x)=1$ for all $x\in A$ (here $m(x)\,x$ is the $m(x)$-fold sum); that is, $A$ itself is the only multiset of $|A|$ elements of $A$ whose sum is the sum of $A$.
--
--   **Theorem.** The total mass of the higher rows (`total t P Q`) satisfies
--
--   $$\sum_{j\in t}2^{-|P_j|-|Q_j|}\le\frac1{16}.$$
--
--   Role: Section 4.4, conditioning on the rank-two rows when there are three of them ($m_2=3$; at most three exist by Section 4.1). The three rank-two rows contribute $3/16$, so with this bound `Fixed.balanced_multiple` obtains $F\le 1/4$. This is the case $m_2\ge 2$ of (S2) in Lemma 4.1(i).
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `Research.Modulus.SignedRows.Pairs.three` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalRows/Multiple.lean#L96-L132

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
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

namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N} {i j k : ι}

theorem Pairs.three (h : Pairs A s P Q z) (high : High A t P Q z)
    (meet : ∀ i ∈ s, Meets t P Q (P i) (Q i)) (size : 3 ≤ s.card) : total t P Q ≤ 1/16 := by sorry
end
end Research.Modulus.SignedRows

end Renneson
