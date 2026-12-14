-- Prove2me | Theorems.hex_c7.hex_e6.Thm_Renneson_Research_Modulus_SignedRows_mass_s4
-- name    : Renneson.Research.Modulus.SignedRows.mass_s4
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:22:04.418898+00:00
-- url     : https://prove2.me/theorems/c7e69362-87a6-5c69-b88e-85cefbb8a1d0
-- title:
--   Mass bound (S4) with marked rank-two rows at one displacement
-- statement:
--   Let $N\ge 1$ be an integer (`NeZero N`), $A\subseteq\mathbb{Z}/N\mathbb{Z}$ a finite set, $\iota$ an index type, $P,Q:\iota\to$ finite subsets of $\mathbb{Z}/N\mathbb{Z}$, and $z\in\mathbb{Z}/N\mathbb{Z}$. Index $i$ stands for the signed row $P_i-Q_i$, and $\sigma(X)=\sum_{x\in X}x$. Let $s,t\subseteq\iota$ be finite. The mass of a row of sizes $(p,q)$ is the rational number $2^{-p-q}$ (`mass p q`). Let $S_{22}=\{i\in s : |P_i|=|Q_i|=2\}$ (`small22 s P Q`). Assume:
--
--   - `Rows A s P Q`: for every $i\in s$, $P_i\subseteq A$, $Q_i\subseteq A$ and $P_i\cap Q_i=\emptyset$; and $(P_i,Q_i)=(P_j,Q_j)$ with $i,j\in s$ implies $i=j$. No displacement condition is imposed on $s$;
--   - `Board A`: doubling is injective on $A$ ($x+x=y+y$ with $x,y\in A$ implies $x=y$), and $A$ is *valid* (`Valid`): for every $m:\mathbb{Z}/N\mathbb{Z}\to\mathbb{Z}_{\ge 0}$ with $\sum_{x\in A}m(x)=|A|$ and $\sum_{x\in A}m(x)\,x=\sum_{x\in A}x$ one has $m(x)=1$ for all $x\in A$ (here $m(x)\,x$ is the $m(x)$-fold sum); that is, $A$ itself is the only multiset of $|A|$ elements of $A$ whose sum is the sum of $A$;
--   - the family is crossing (`Crossing s P Q`): $P_i\cap Q_j\ne\emptyset$ for all distinct $i,j\in s$;
--   - $|P_i|+|Q_i|\ge 4$ for all $i\in s$. Equivalently, each row has sizes $(2,2)$ or at least three elements on one side;
--   - `Fixed A t P Q z`: for every $i\in t$, $P_i\subseteq A$, $Q_i\subseteq A$, $P_i\cap Q_i=\emptyset$ and $\sigma(P_i)-\sigma(Q_i)=z$ (the displacement, `disp`); moreover $(P_i,Q_i)=(P_j,Q_j)$ with $i,j\in t$ implies $i=j$. Thus $t$ indexes distinct signed rows on $A$ with common displacement $z$;
--   - $t\subseteq S_{22}$.
--
--   **Theorem.**
--
--   $$\sum_{i\in s}2^{-|P_i|-|Q_i|}\le\frac{5}{16}+\frac{|S_{22}|-|t|}{64},$$
--
--   where the difference is taken in $\mathbb{Q}$ (it is nonnegative since $t\subseteq S_{22}$). In the paper's terms, the $l=|t|$ marked rank-two rows share the displacement $z$. The $v=|S_{22}|-|t|$ unmarked rank-two rows are unrestricted in displacement.
--
--   Role: inequality (S4) of Section 4.2, consequence (ii). Taking $t=S_{22}$ gives `Fixed.balanced_medium`: $F\le 5/16$ for balanced rows of rank at least two at one displacement. That bound is used in the induction for $F<1/3$ and in the gain-one bound of Lemma 4.1. It is also applied at the corners in Section 4.5.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `Research.Modulus.SignedRows.mass_s4` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalRows/Small.lean#L32-L85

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
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

theorem mass_s4 (h : Rows A s P Q) (board : Board A)
    (hc : Crossing s P Q) (large : ∀ i ∈ s, 4 ≤ (P i).card + (Q i).card)
    (hm : Fixed A t P Q z) (ht : t ⊆ small22 s P Q) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤
      5/16 + (((small22 s P Q).card:ℚ) - t.card)/64 := by sorry
end
end Research.Modulus.SignedRows

end Renneson
