-- Prove2me | Theorems.hex_4d.hex_5e.Thm_ChvatalOneHard398_SAT_lemma_18_core
-- name    : ChvatalOneHard398.SAT.lemma_18_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:01:44.299647+00:00
-- url     : https://prove2.me/theorems/4d5e8a1d-4a12-54b6-b30e-351621dd26e3
-- title:
--   Lemma 18 (without the running time) — exact-one systems as three-literal formulas
-- statement:
--   Let $\mathcal T$ be a family of nonempty sets of literals on variables $x_1,\dots,x_N$, and let
--
--   $$X(\mathcal T)=\Big\{x\in[0,1]^N:\ \sum_{\ell\in T}\ell(x)=1\ \text{for every }T\in\mathcal T\Big\}.$$
--
--   Let $F$ be the formula obtained by splitting every set with more than three literals into sets of three literals with new variables, and writing each set $\{\ell_1,\dots,\ell_k\}$ ($k\le 3$) as the clause $\{\ell_1,\dots,\ell_k\}$ together with the clauses $\{\bar\ell_i,\bar\ell_j\}$ for $i<j$. Then:
--
--   1. $F$ is well formed, has at most $N+\sum_{T\in\mathcal T}|T|$ variables, and its clauses have at most three literals;
--   2. the satisfying assignments of $F$ correspond one-to-one to the integral vectors of $X(\mathcal T)$;
--   3. if every rational subpolyhedron of $X(\mathcal T)$ has Chvátal rank at most one, then so does every rational subpolyhedron of the SAT polytope $P(F)$.
--
--   This is Lemma 18 of the paper without its running-time clause; it is the step that turns exact-one systems into SAT polytopes while preserving the rank promise.
-- source:
--   Alberto Del Pia, 0/1 integer programming over polytopes of Chvátal rank one is as hard as lattice problems, STOC 2027 submission #398, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/398.pdf, Lemma 18, p. 19

import Mathlib
import Definitions.hex_93.hex_a7.Def_ChvatalOneHard398_SAT_Encoding

namespace ChvatalOneHard398.SAT

theorem lemma_18_core (T : Formula) (hT : T.WellFormed) :
    (exactToSAT T).WellFormed ∧ (exactToSAT T).N ≤ T.N + literalCount T ∧
      (∀ C ∈ (exactToSAT T).clauses, C.card ≤ 3) ∧
      Nonempty (assignments (exactToSAT T) ≃ integralPoints (exactOne T)) ∧
      (hereditaryRankOne (exactOne T) → hereditaryRankOne (satPolytope (exactToSAT T))) := by sorry

end ChvatalOneHard398.SAT
