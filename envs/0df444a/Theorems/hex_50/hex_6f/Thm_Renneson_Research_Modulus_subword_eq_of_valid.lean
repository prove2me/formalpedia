-- Prove2me | Theorems.hex_50.hex_6f.Thm_Renneson_Research_Modulus_subword_eq_of_valid
-- name    : Renneson.Research.Modulus.subword_eq_of_valid
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:22:00.140181+00:00
-- url     : https://prove2.me/theorems/506f65c5-c8f4-54f1-acbd-7e7aa7457128
-- title:
--   A subset of a valid set has no rival
-- statement:
--   Let $N$ be any natural number (for $N=0$, $\mathbb{Z}/0\mathbb{Z}=\mathbb{Z}$) and let $A\subseteq\mathbb{Z}/N\mathbb{Z}$ be a finite *valid* set (`Valid`): for every $m:\mathbb{Z}/N\mathbb{Z}\to\mathbb{Z}_{\ge 0}$ with $\sum_{x\in A}m(x)=|A|$ and $\sum_{x\in A}m(x)\,x=\sum_{x\in A}x$ one has $m(x)=1$ for all $x\in A$ (here $m(x)\,x$ is the $m(x)$-fold sum); that is, $A$ itself is the only multiset of $|A|$ elements of $A$ whose sum is the sum of $A$.
--
--   Let $v$ and $w$ be finite multisets of elements of $\mathbb{Z}/N\mathbb{Z}$ such that
--
--   - $v\le A$ as multisets, i.e. $v$ is a sub-multiset of $A$: a subset of $A$, each element occurring at most once;
--   - every element of $w$ lies in $A$ (repetitions are allowed in $w$);
--   - $|w|=|v|$, sizes counted with multiplicity;
--   - $\sum w=\sum v$ in $\mathbb{Z}/N\mathbb{Z}$, sums taken with multiplicity.
--
--   **Theorem.** Then
--
--   $$w=v\quad\text{as multisets.}$$
--
--   The proof adjoins the complement $A\setminus v$ to both $v$ and $w$. The result has $|A|$ letters and the sum of $A$, so validity forces it to equal $A$.
--
--   Role: Section 2: "a rival of a subset is a different word of the same length and sum; its existence contradicts validity, since adjoining the complement of the subset would give a second representation of $A$." This no-rival principle is the basic uniqueness tool of the whole proof, used for example in the uniqueness of exterior words in the four-label argument of Section 3.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `Research.Modulus.subword_eq_of_valid` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/ExchangePacking.lean#L26-L43

import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02

namespace Renneson

namespace Research.Modulus
open Finset

theorem subword_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {v w : Multiset (ZMod N)} (hvA : v ≤ A.val) (hw : ∀ x ∈ w, x ∈ A)
    (hlen : w.card = v.card) (hs : w.sum = v.sum) : w = v := by sorry
end Research.Modulus

end Renneson
