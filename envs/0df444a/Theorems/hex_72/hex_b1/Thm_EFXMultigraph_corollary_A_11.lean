-- Prove2me | Theorems.hex_72.hex_b1.Thm_EFXMultigraph_corollary_A_11
-- name    : EFXMultigraph.corollary_A_11
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:56:44.553822+00:00
-- url     : https://prove2.me/theorems/72b11a3e-8fc9-5e41-8fe0-4ebd41fe24e0
-- title:
--   Corollary A.11 — Algorithm 5 terminates in polynomial time in m for cancelable valuations
-- statement:
--   Corollary A.11 (arXiv:2606.18665v1, p. 34). Algorithm 5 terminates in polynomial time in $m$ when the valuations are cancelable: for a fixed polynomial $p$, on every pair $i\ne j$ of every cancelable instance it has a terminating run, every modified-PR execution on a partition of $E_{i,j}$ makes at most $p(m)$ transfers, and every partial run costs at most $p(m)$ (loop iterations plus PR transfers).
--
--   Differences from the source:
--   - reading: the procedure's tie-breaking is unspecified (argmax / argmin / which good is moved) → the procedure is a transition relation and the conclusion holds for every resolution of the ties; reason: the source's arguments do not depend on how ties are broken
--   - reading: "terminates in polynomial time in m" → a terminating run exists, every modified-PR execution on a partition of E_{i,j} has ≤ p(m) transfers, and every partial run has iterations + transfers ≤ p(m), for one polynomial p; reason: each transfer and each loop test is a constant number of argmax/comparison computations over at most m goods (O(m) valuation queries), which the paper treats as elementary
-- source:
--   arXiv:2606.18665v1, Corollary A.11, p. 34 (PDF 34)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Corollary A.11 (arXiv:2606.18665v1, p. 34). Algorithm 5 terminates in polynomial time in `m`
when the valuations are cancelable: there is a polynomial `p` such that for every pair of agents
`i ≠ j` of every cancelable instance, Algorithm 5 has a terminating execution, every execution of
the modified PR algorithm on a partition of `E_{i,j}` makes at most `p(m)` transfers, and every
partial execution of Algorithm 5 (iterations plus PR transfers) costs at most `p(m)`. -/
theorem corollary_A_11 :
    ∃ p : Polynomial ℕ, ∀ (n m : ℕ) (I : MultigraphInstance n m), I.Cancelable →
      ∀ i j : Fin n, i ≠ j →
        (∃ (T : Alg5Trace (Fin m)) (aij bij aji bji : Finset (Fin m)),
          Alg5Run (I.v i) (I.v j) (I.graph.Eij i j) T ∧
            Alg5Output (I.v i) (I.v j) T aij bij aji bji) ∧
        (∀ (A B : Finset (Fin m)) (σ : ℕ → Finset (Fin m) × Finset (Fin m)) (len : ℕ),
          Disjoint A B → A ∪ B = I.graph.Eij i j → σ 0 = (A, B) →
            (ModPRExec (I.v i) σ len ∨ ModPRExec (I.v j) σ len) → len ≤ p.eval m) ∧
        (∀ (T : Alg5Trace (Fin m)) (k₀ : ℕ),
          Alg5Prefix (I.v i) (I.v j) (I.graph.Eij i j) T k₀ → Alg5PrefixCost T k₀ ≤ p.eval m) := by sorry

end EFXMultigraph
