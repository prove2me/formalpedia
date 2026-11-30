-- Prove2me | Theorems.hex_8d.hex_ed.Thm_SignFreeOracle_Separation_Diag_conversion
-- name    : SignFreeOracle.Separation.Diag.conversion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:58:20.217744+00:00
-- url     : https://prove2.me/theorems/8ded8e23-aa4f-5f72-b8cc-a056df839f6b
-- title:
--   MA verifiers as query algorithms on one graph block
-- statement:
--   Every MA verifier $V$ relative to a joined oracle is a polynomial-query adaptive algorithm on the adjacency list of any one graph block.
--
--   Precisely, there are polynomials $p,q$ (depending only on $V$) such that for all $1\le m$, $n\le m$ and all graph blocks $(G_k,\pi_k)_k$, there is a randomized adaptive query algorithm $A$ with witness input in $\{0,1\}^{p(m)}$ and at most $q(m)$ queries such that for every graph $G$ on $2^m$ labels with maximum degree at most $2n$, every labelling $\pi$ and every $w\in\{0,1\}^{p(m)}$,
--   $$\Pr\bigl[A^{O_{G,\pi}}(w)=1\bigr]=\Pr\bigl[V^{O'}(0^n,w_{\le |w_V|})=1\bigr],$$
--   where $O_{G,\pi}$ is the adjacency-list oracle of $(G,\pi)$, $O'$ is the joined oracle with block $m$ replaced by $(G,\pi)$, and $w_{\le|w_V|}$ is the prefix of $w$ of the witness length of $V$ at $n$. Moreover $|w_V|\le p(m)$.
--
--   The algorithm simulates $V$ step by step, answering each graph-block query with at most $2n+1$ adjacency-list queries and each simulation-block query by a nested simulation; the padding rule of the simulation block keeps the total number of queries polynomial. This is the reduction from the relativized classes to the query model used in the proof of Theorem 1.1.
-- source:
--   Hamoudi-Le Borgne-Teganahally Sridhara, Quantum Advantage with Sign-Free Proofs (arXiv 2601), Sec. 5, proof of Theorem 1.1 (simulating the verifier with graph-oracle queries)

import Definitions.hex_03.hex_5e.Def_SignFreeOracle_Separation_Diag
import Definitions.hex_ff.hex_5c.Def_SignFreeOracle_Separation_Experiments

set_option autoImplicit false

namespace SignFreeOracle.Separation.Diag

open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

theorem conversion (V : MAVerifier) : ∃ p q : Polynomial ℕ, ∀ n m : ℕ, 1 ≤ m → n ≤ m →
    V.witnessLength.eval n ≤ p.eval m ∧
    ∀ (Gs : (m : ℕ) → SimpleGraph (Fin (2 ^ m))) (πs : (m : ℕ) → Equiv.Perm (Fin (2 ^ m))),
    ∃ A : RandomQuery (Fin (2 ^ m) × ℕ) (Fin (2 ^ m)) (Bits (p.eval m)),
      A.budget (q.eval m) ∧
      ∀ (G : SimpleGraph (Fin (2 ^ m))) (π : Equiv.Perm (Fin (2 ^ m))), maxDegree G ≤ 2 * n →
      ∀ w : Bits (p.eval m),
        A.accept (anyGraphQuery G π) w =
          V.accept (joinedOracle (Function.update Gs m G) (Function.update πs m π))
            (List.replicate n false) ((List.ofFn w).take (V.witnessLength.eval n)) := by sorry

end SignFreeOracle.Separation.Diag
