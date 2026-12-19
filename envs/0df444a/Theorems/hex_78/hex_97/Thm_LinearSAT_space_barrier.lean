-- Prove2me | Theorems.hex_78.hex_97.Thm_LinearSAT_space_barrier
-- name    : LinearSAT.space_barrier
-- status  : Open
-- author  : @kaoru123XD
-- created : 2026-12-19T01:24:49.911581+00:00
-- url     : https://prove2.me/theorems/7897065b-e397-5078-b947-a604426c7000
-- title:
--   A small-space obstruction to linear-time SAT
-- statement:
--   Fix $p,q\in\mathbb N$ with $q>0$ and $p^2+pq<q^2$, equivalently $0\le p/q<(\sqrt5-1)/2$. The target rules out a single correct SAT decider that simultaneously meets
--
--   $$
--   t(x)\le C(|x|+1),\qquad 1\le S(n),\qquad S(n)^q\le K(n+1)^p
--   $$
--
--   for all inputs $x$ and all lengths $n$, for fixed positive integers $C,K$. Here $S$ is a length-dependent natural limit. The machine may access only ordinary work addresses $0,\dots,S(n)-1$ on inputs of length $n$. A prohibited load or store repeats the same state forever. The read-only input, fixed registers and write-only output are separate.
--
--   This is a proposed consequence of a time–space tradeoff for the precise model used here. The main conjecture has no corresponding small-space constraint.
-- source:
--   R. Williams, Alternation-Trading Proofs, Linear Programming, and Lower Bounds, ACM Trans. Comput. Theory, 2013, §§2 and 4.5, Theorem 4.11 and footnote 9, pp. A:17–18 of the author version. https://people.csail.mit.edu/rrw/automated-lbs.pdf#page=18 https://doi.org/10.1145/2493246.2493249 Linear-time corollary with a rational space exponent and explicit transfer obligations for this encoding and RAM.

import Definitions.hex_c3.hex_49.Def_LinearSAT_Core

open AtlasA AtlasA.RAM LinearSAT

theorem LinearSAT.space_barrier (p q : Nat) (hq : 0 < q)
    (hp : p ^ 2 + p * q < q ^ 2) :
    ¬ ∃ (M : Machine) (C K : Nat) (S : Nat → Nat),
      0 < C ∧ 0 < K ∧
      (∀ n, 0 < S n ∧ S n ^ q ≤ K * (n + 1) ^ p) ∧
      ∀ x : Bits, ∃ b out,
        run M.prog (C * (x.length + 1)) (fun _ => 0)
          { M.start x with limit := S x.length } = some (b, out) ∧
        (b = true ↔ SAT x) := by sorry
