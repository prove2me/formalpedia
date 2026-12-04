-- Prove2me | Theorems.hex_8b.hex_5e.Thm_StrictBoundedRuns_seam_lattice
-- name    : StrictBoundedRuns.seam_lattice
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-04T15:13:20.70048+00:00
-- url     : https://prove2.me/theorems/8b5e2a93-f320-5917-840b-671b284b1d9c
-- title:
--   States with a common AA future and a B past are congruent modulo $2^{33}3^{13}5$
-- statement:
--   Use the guarded maps $A,B$ (guards $v_2(81x+7)=11$ and $16$; $\mathrm{step}(a,x)=(3^{t_a}x+c_a)/2^{b_a}$ with $(b,t,c)=(11,7,189)$ for $A$ and $(16,10,5103)$ for $B$), native starts $x\equiv 9 \pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$ of a word $w$ over $\{A,B\}$, "$w$ is successful from $x$" (`Successful`), $K(w)=\sum_{a\in w}b_a$ (`wordClock`), $P(w)=\sum_{a\in w}t_a$ (`wordTernary`) and the integer numerator $N(w)$ with $2^{K(w)}\mathrm{walk}(w,x)=3^{P(w)}x+N(w)$ (`wordNumerator`).
--
--   **Theorem.** Let $y=\mathrm{step}(B,w)$ and $z=\mathrm{step}(B,v)$, where $w,v$ satisfy the $B$ guard and themselves have strict predecessors, and suppose $AA$ is successful from $y$ and from $z$ and some further guard holds after $AA$ in each case. Then
--
--   $$y\equiv z\pmod{68475651442606080},\qquad 68475651442606080=2^{33}\cdot3^{13}\cdot 5.$$
--
--   States entering a common $AA$ block from a $B$ step thus lie in a single residue class of a fixed large modulus, which constrains where long runs of $A$ letters can start on any strict orbit.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR13.lean, sha256 b4bdb7f25ab03fcb29f84a27650254ef03dd0a77548aee8e5eaf1b75ceb7ab97. Original formalization of this contribution; no external source. Theorem seam_lattice.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_c6.hex_5e.Def_collatzStrictBoundedRunsFactors

namespace StrictBoundedRuns

theorem seam_lattice {y z w v : ℕ} {a b : Letter}
    (hy : Successful [Letter.A, Letter.A] y)
    (hz : Successful [Letter.A, Letter.A] z)
    (hgy : Guard a (walk [Letter.A, Letter.A] y))
    (hgz : Guard b (walk [Letter.A, Letter.A] z))
    (hw : HasStrictPredecessor w)
    (hv : HasStrictPredecessor v)
    (hBy : Guard Letter.B w)
    (hBz : Guard Letter.B v)
    (hey : step Letter.B w = y)
    (hez : step Letter.B v = z) :
    Nat.ModEq 68475651442606080 y z := by sorry

end StrictBoundedRuns
