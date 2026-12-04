-- Prove2me | Theorems.hex_aa.hex_0b.Thm_StrictBoundedRuns_successful_cylinder_modEq
-- name    : StrictBoundedRuns.successful_cylinder_modEq
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-03T13:44:31.506905+00:00
-- url     : https://prove2.me/theorems/aa0b7cfe-c82d-5447-8b8f-e3888ae94487
-- title:
--   Starts admitting the same successful word are congruent modulo $10\cdot 2^{\mathrm{wordClock}(w)}$
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, the predicate "$w$ is successful from $x$" ($x$ native and every guard along $w$ holds), and the word clock $\mathrm{wordClock}(w)=\sum_{a\in w}\kappa(a)$ with $\kappa(A)=11$, $\kappa(B)=16$, all from the definition bundle `collatzStrictBoundedRuns`.
--
--   **Theorem.** Let $w$ be a word and let $x,y\in\mathbb{N}$ be such that $w$ is successful from $x$ and from $y$. Then
--
--   $$x\equiv y \pmod{10\cdot 2^{\mathrm{wordClock}(w)}}.$$
--
--   So the set of starts from which a fixed word is successful lies in a single residue class (a cylinder) whose modulus grows exponentially in the clock of the word; in particular such a start below the modulus is unique.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunCyl.lean, sha256 22af8a25a8d4772f91d85d3b4718612f8edc84beb8e62e8e548c7c7b89bbb321 (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Theorem successful_cylinder_modEq.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_d4.hex_84.Def_collatzStrictBoundedRuns

namespace StrictBoundedRuns

theorem successful_cylinder_modEq
    {w : List Letter} {x y : ℕ}
    (hx : Successful w x) (hy : Successful w y) :
    Nat.ModEq (10 * 2 ^ wordClock w) x y := by sorry

end StrictBoundedRuns
