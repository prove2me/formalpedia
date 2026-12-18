-- Prove2me | Theorems.hex_5b.hex_bf.Thm_DemandTypeContracts_theorem_5_3_implementation
-- name    : DemandTypeContracts.theorem_5_3_implementation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:23:16.347045+00:00
-- url     : https://prove2.me/theorems/5bbffe00-8c56-586a-90f6-c0b3349532a8
-- title:
--   Algorithm 1 runs in polynomial time on the real-RAM (Theorem 5.3, part 2)
-- statement:
--   There is a single program $P$ of the unit-cost real-RAM with a value oracle, together with constants $a, d \in \mathbb N$, such that the following holds for every $n \ge 1$. Let $V_n \subseteq \{-1,0,1\}^n$ be a demand cover, given as a duplicate-free list $L$ of its vectors (each encoded by the bit masks of its positive and negative coordinates), let $f \in \mathrm{Ctype}(V_n)$ be accessible through value queries, and let $p \in \mathbb R^n$. Started on these inputs, $P$ halts within
--   $$a\,\bigl((n+1)(|L|+1)\bigr)^d$$
--   steps, and the bundle encoded by the bit mask in its natural-number register $N_0$ is the output $S_n$ of some run of Algorithm 1 on $(V_n, f, p)$.
--
--   This is the running-time half of Theorem 5.3 of the source: Algorithm 1 can be implemented in time polynomial in $n$ and $|V_n|$, since each stage only scans the at most $|V_n|+1$ adjacent bundles of the current bundle.
--
--   **Formalization Note** Every executed instruction, including each value query, costs one step. Natural-number registers support constants, addition, truncated subtraction and comparison; real registers support rational constants, field operations and comparison.
-- source:
--   Baldwin, Dütting, Feldman, Schlesinger, Combinatorial Contracts Through Demand Types, arXiv:2604.15125v1, p. 19 Algorithm 1 and p. 20 Theorem 5.3 (polynomial running time in |V_n| and n)

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Theorem 5.3 (p. 20), running-time part: one uniform program of the
unit-cost real-RAM with a value oracle, given the cover as a list, the prices and the oracle,
halts within a polynomial in `n` and `|V_n|` number of steps with the output of a run of
Algorithm 1 in register `N 0`. -/
theorem theorem_5_3_implementation :
    ∃ (P : Program) (a d : ℕ), ∀ n, 0 < n → ∀ (V : Cover n), IsDemandCover V →
      ∀ (L : List (SignedVector n)), L.Nodup → {v | v ∈ L} = V →
        ∀ (f : Valuation n), f ∈ demandType V → ∀ (p : Price n),
          let s := P.after (⟨f, List.ofFn p, encodeCover L⟩ : OracleInput n)
            (a * ((n + 1) * (L.length + 1)) ^ d)
          P.IsHalted s ∧ ∃ R : AlgorithmOneRun V f p, R.output = bundleOfMask n (s.natReg 0) := by sorry

end DemandTypeContracts
