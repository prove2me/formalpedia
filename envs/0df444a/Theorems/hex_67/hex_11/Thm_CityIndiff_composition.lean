-- Prove2me | Theorems.hex_67.hex_11.Thm_CityIndiff_composition
-- name    : CityIndiff.composition
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:14:51.227806+00:00
-- url     : https://prove2.me/theorems/6711f93d-9fb6-5f15-8845-227ea358fad9
-- title:
--   Composition for single-stage games
-- statement:
--   Let $C$ be a construction and $S$ a simulator such that every distinguisher of cost at most $N$ has indifferentiability advantage at most $\varepsilon$. For every single-stage game $G$ and adversary $A$ such that each invocation of $A$ costs at most $n_A$ and every run of $G$ costs at most $N$ when each adversary invocation is charged $n_A$,
--   $$\Big|\Pr\big[G^{C^f}(A^{C^f,f})=1\big]-\Pr\big[G^F\big((A^S)^F\big)=1\big]\Big|\le\varepsilon,$$
--   where $A^S$ = `simAdv S A` is the fixed transformation answering $A$'s primitive queries by $S$ (one simulator state across all invocations) and forwarding its hash queries to $F$.
-- source:
--   U. Maurer, R. Renner, C. Holenstein, Indifferentiability, impossibility results on reductions, and applications to the random oracle methodology, TCC 2004, https://eprint.iacr.org/2003/161 (composition theorem); J.-S. Coron, Y. Dodis, C. Malinaud, P. Puniya, Merkle-Damgård revisited: how to construct a hash function, CRYPTO 2005, https://cs.nyu.edu/~dodis/ps/merkle.pdf (Theorem 2.1)

import Mathlib
import Definitions.hex_36.hex_bf.Def_CityIndiff

open CityIndiff

/-- **Composition (Maurer–Renner–Holenstein 2004).** If every distinguisher of total
query cost at most `N` has indifferentiability advantage at most `ε` against `C` with
the simulator `S`, then for every single-stage game `G` and adversary `A` (each
invocation of `A` costing at most `nA`, and `G` of cost at most `N` when each adversary
invocation is charged `nA`), the game's success probability in the real world (hash
`C^f`, adversary with `(C^f, f)`) and in the random-oracle model with the fixed
transformed adversary `simAdv S A` differ by at most `ε`. -/
theorem CityIndiff.composition {X Y M Z GQ GR : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [Fintype M] [DecidableEq M] [Fintype Z]
    (C : M → OComp X Y Z) (S : Sim X Y M Z) (cost : M ⊕ X → ℕ) (N : ℕ) (ε : ℝ)
    (hind : ∀ D : Dist X Y M Z, D.costLE cost N → advIndiff C S D ≤ ε)
    (G : Game M Z GQ GR) (A : GAdv (M ⊕ X) (Z ⊕ Y) GQ GR) (nA : ℕ)
    (hA : ∀ ω st g, (A.step ω st g).costLE cost nA)
    (hG : ∀ ω, (G.run ω).costLE (Sum.elim (fun m => cost (.inl m)) (fun _ => nA)) N) :
    |probRealGame C G A - probIdealGame G (simAdv S A)| ≤ ε := by sorry
