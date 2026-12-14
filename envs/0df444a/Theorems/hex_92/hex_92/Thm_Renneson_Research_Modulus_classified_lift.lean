-- Prove2me | Theorems.hex_92.hex_92.Thm_Renneson_Research_Modulus_classified_lift
-- name    : Renneson.Research.Modulus.classified_lift
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T19:30:04.23478+00:00
-- url     : https://prove2.me/theorems/9292c8c0-33bc-509d-bbe4-7efaa94a565f
-- title:
--   Lifting a classified projection to binary form
-- statement:
--   Let $m\ge 1$ and let $A\subseteq\mathbb{Z}/2m\mathbb{Z}$ be a finite set. The set $A$, with $n=|A|$ elements, is *valid* (`Valid`) if for every $m:\mathbb{Z}/2m\mathbb{Z}\to\mathbb{Z}_{\ge 0}$ with $\sum_{a\in A}m(a)=n$ and $\sum_{a\in A}m(a)\,a=\sum_{a\in A}a$ one has $m(a)=1$ for all $a\in A$ (here $m(a)\,a$ is the $m(a)$-fold sum); that is, $A$ itself is the only multiset of $n$ elements of $A$ with the sum of $A$. For $m\ge 1$, `foldMap m` $:\mathbb{Z}/2m\mathbb{Z}\to\mathbb{Z}/m\mathbb{Z}$ is the canonical reduction ring homomorphism. Doubling is *injective* on $A$ (`DoubleInj A`) if $x+x=y+y$ with $x,y\in A$ forces $x=y$. The set $A$ is *affinely equivalent* to $B$ (`AffineEquivalent A B`, written $A\sim B$) if there are $u,v\in\mathbb{Z}/M\mathbb{Z}$ with $u$ a unit and $\{ux+v : x\in A\}=B$. The set $A$ has *binary form* (`BinaryForm A`) if there is $j<n$ with $M+2^j=2^n$, $2^j\le n$ and $A\sim B_n$, where $B_n=\{2^i : 0\le i<n\}$ read in $\mathbb{Z}/M\mathbb{Z}$ (`binaryCoins n M`). The set $A$ is the *even exception* (`EvenException A`) if $n$ is even, $M=2h$ for a natural number $h$ with $h+1=2^{n-1}$, and $A\sim E_n=\{h\}\cup\{2^i : 1\le i\le n-1\}$ (the set `insert h (evenCycle (n-1) M)`, where `evenCycle r M` is the image of `binaryCoins r M` under doubling). (Both forms are read at the modulus of the set in question.)
--
--   **Theorem.** Suppose $A$ is valid, doubling is not injective on $A$, $|A|\ge 6$, and the projected set $\bar A=\{\,\mathrm{foldMap}_m(a) : a\in A\,\}\subseteq\mathbb{Z}/m\mathbb{Z}$ has binary form or is the even exception. Then $A$ has binary form (at modulus $2m$).
--
--   The proof first shows that projection preserves the size ($|\bar A|=|A|$). A binary projection with deficit $2^j$ lifts to a binary form of deficit $2^{j+1}$. An even-exception projection cannot occur, because its lift would violate validity.
--
--   Role: the lifting step of Section 2. With the base theorem for injective doubling it drives the induction on the $2$-adic valuation of the modulus in the classification.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `Research.Modulus.classified_lift` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalReduction/Reduction.lean#L39-L53

import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic
import Definitions.hex_4b.hex_79.Def_RennesonMinModulusDefs03

namespace Renneson

namespace Research.Modulus
open Finset

theorem classified_lift {m : ℕ} [NeZero m] {A : Finset (ZMod (2*m))}
    (hv : Valid A) (hn : ¬ DoubleInj A) (size : 6 ≤ A.card)
    (down : BinaryForm (A.image (foldMap m)) ∨ EvenException (A.image (foldMap m))) :
    BinaryForm A := by sorry
end Research.Modulus

end Renneson
