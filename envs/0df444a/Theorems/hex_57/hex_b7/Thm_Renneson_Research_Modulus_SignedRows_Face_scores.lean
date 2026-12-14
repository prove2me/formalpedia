-- Prove2me | Theorems.hex_57.hex_b7.Thm_Renneson_Research_Modulus_SignedRows_Face_scores
-- name    : Renneson.Research.Modulus.SignedRows.Face.scores
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:20:01.840457+00:00
-- url     : https://prove2.me/theorems/57b76df4-e736-5380-b232-87fcb5ad8179
-- title:
--   Nine local weights around a rank-two row sum to at most 24
-- statement:
--   Let $N\ge 1$ be an integer (`NeZero N`), $A\subseteq\mathbb{Z}/N\mathbb{Z}$ a finite set, $\iota$ an index type, $P,Q:\iota\to$ finite subsets of $\mathbb{Z}/N\mathbb{Z}$, and $z\in\mathbb{Z}/N\mathbb{Z}$. Index $i$ stands for the signed row $P_i-Q_i$, and $\sigma(X)=\sum_{x\in X}x$. Let further $s\subseteq\iota$ be finite, $n:\iota\to\mathbb{N}$, $C\subseteq\mathbb{Z}/N\mathbb{Z}$ finite, and $a,b,c,d\in\mathbb{Z}/N\mathbb{Z}$. The hypothesis `Face A s P Q z n C a b c d` consists of:
--
--   1. `Fixed A s P Q z`: for every $i\in s$, $P_i\subseteq A$, $Q_i\subseteq A$, $P_i\cap Q_i=\emptyset$ and $\sigma(P_i)-\sigma(Q_i)=z$ (the displacement, `disp`); moreover $(P_i,Q_i)=(P_j,Q_j)$ with $i,j\in s$ implies $i=j$. Thus $s$ indexes distinct signed rows on $A$ with common displacement $z$;
--   2. `Board A`: doubling is injective on $A$ ($x+x=y+y$ with $x,y\in A$ implies $x=y$), and $A$ is *valid* (`Valid`): for every $m:\mathbb{Z}/N\mathbb{Z}\to\mathbb{Z}_{\ge 0}$ with $\sum_{x\in A}m(x)=|A|$ and $\sum_{x\in A}m(x)\,x=\sum_{x\in A}x$ one has $m(x)=1$ for all $x\in A$ (here $m(x)\,x$ is the $m(x)$-fold sum); that is, $A$ itself is the only multiset of $|A|$ elements of $A$ whose sum is the sum of $A$;
--   3. every row is balanced of rank at least three: $|P_i|=|Q_i|\ge 3$ for $i\in s$;
--   4. $a,b,c,d$ are pairwise distinct and $C=\{a,b,c,d\}$;
--   5. every row crosses the row $ab-cd$ (`Meets`): $Q_i\cap\{a,b\}\ne\emptyset$ and $P_i\cap\{c,d\}\ne\emptyset$ for all $i\in s$;
--   6. $n_i=|P_i|$ for all $i\in s$.
--
--   It is not assumed that $a,b,c,d\in A$ or that $a+b-c-d=z$. A set $T\subseteq C$ is a sign assignment on the core: positive on $T$, negative on $C\setminus T$. Its conditional mass keeps the rows agreeing with $T$ on the core and deletes the core from them. The site weight (`siteW`) is
--
--   $$W(T)=64\,\mu(T)-20,\qquad \mu(T)=\sum_{\substack{i\in s\\ P_i\cap C\subseteq T,\ Q_i\cap T=\emptyset}}2^{-|P_i\setminus C|-|Q_i\setminus C|}.$$
--
--   **Theorem.**
--
--   $$W(\{c,d\})+W(\{a,c\})+W(\{b,c\})+W(\{b,d\})+W(\{a,d\})+W(\{c\})+W(\{b,c,d\})+W(\{d\})+W(\{a,c,d\})\le 24.$$
--
--   Role: Section 4.5 ("Summing the nine weights"). The nine assignments are the center $\{c,d\}$, the four corners and the four edges. $W=2(32\mu-10)$ is twice the paper's local weight, so this is the bound $\sum w\le 12$. `Face.bound` converts it into total mass at most $51/256$ for the rows of $s$. With the rank-two row this gives $F\le 1/16+51/256=67/256$, the case $m_2=1$ of (S2) in Lemma 4.1(i).
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `Research.Modulus.SignedRows.Face.scores` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalRows/Single.lean#L14-L23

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
variable {A C : Finset (ZMod N)} {s : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {n : ι → ℕ} {z a b c d : ZMod N}

theorem Face.scores (h : Face A s P Q z n C a b c d) :
    siteW s P Q C {c,d} + siteW s P Q C {a,c} + siteW s P Q C {b,c} +
      siteW s P Q C {b,d} + siteW s P Q C {a,d} + siteW s P Q C {c} +
      siteW s P Q C {b,c,d} + siteW s P Q C {d} + siteW s P Q C {a,c,d} ≤ 24 := by sorry
end
end Research.Modulus.SignedRows

end Renneson
