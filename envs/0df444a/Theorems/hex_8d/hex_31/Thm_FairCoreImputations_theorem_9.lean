-- Prove2me | Theorems.hex_8d.hex_31.Thm_FairCoreImputations_theorem_9
-- name    : FairCoreImputations.theorem_9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:47:44.575424+00:00
-- url     : https://prove2.me/theorems/8d3195d5-8736-5ab6-9c86-29550ee4aebb
-- title:
--   Theorem 9 — Algorithm 1 runs in strongly polynomial time, O(m n^3)
-- statement:
--   There is an absolute constant $C$ such that for every assignment game and every run of Algorithm 1 from an initial state: (1) every prefix of $k$ steps costs at most $C\,m\,n^3$ operations in the cost model `runCost` ($m=|E|$, $n=|U|+|V|$); (2) if the weights and the initial core imputation are rational, every profit and clock value along the run is rational of bit size at most $C(L+1)^C$, $L$ the bit size of the input.
--
--   Differences from the source:
--   - encoding: 'strongly polynomial; in particular, in time O(mn^3)' → an absolute C with runCost a k ≤ C·m·n^3 for every run prefix of k steps, and bit size ≤ C·(L+1)^C for every profit and clock value when the weights and the initial imputation are rational; reason: the paper fixes no machine model: runCost charges Section 7.1's 2m + n_E matching calls at n^3 operations each [Kuh55] and m + n operations per event or clock step; both clauses of 'strongly polynomial' are stated
--   - generalization: rational weights (footnote 6) → clause (1) for real weights; reason: the operation count bound does not depend on the weights; rational instances are a special case
--   - encoding: Algorithm 1 → the transition system LeximinStep; reason: the clock moves by the gap to the next event, as in the proof of Theorem 9
--   - reading: the steps the pseudocode leaves open: the scope of the Step 2(d) cleanup, Min-Sub1's set S ('C_i has min in right(C_i)'), Min-Sub3 ('p together with the edge (i, j)', silent on the Frozen or Fully-Repaired component C′), and whether a legitimate edge may join a component to itself → the cleanup removes every subpar T-edge with an endpoint in Bin, S also contains descendants with min on both sides, Min-Sub3 also contains C′ (which keeps its status), and a legitimate edge joins two different components (FairCoreImputations.Algorithm); reason: these readings keep every Bin component a single fundamental component and keep Frozen components in Frozen (Figure 3, Section 7.4); a descendant with min on both sides left out of S would return to Bin and be reactivated and fully repaired at the same clock value, so no profit changes
--   - encoding: graphs on arbitrary finite vertex sets → finite types in Type (universe 0); reason: every finite instance has an isomorphic copy there
--   - encoding: graph G = (U, V, E) with positive edge weights → matrix a : U → V → ℝ, a ≥ 0, with E = {(i, j) | a i j > 0}; reason: a bijection between instances (a = w on E, 0 off E); pairs of weight 0 change no matching weight
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Theorem 9, p. 30 (PDF 31)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic
import Definitions.hex_27.hex_d6.Def_FairCoreImputations_Algorithm

namespace FairCoreImputations

open Finset AssignmentGame.CoreLP

/-- Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Theorem 9,
p. 30 (PDF 31): Algorithm 1 runs in strongly polynomial time; in particular, in time
`O(m n³)`.

**Formalization Note.** `m = |E|`, `n = |U| + |V|`. Cost model (`runCost`): the classification
of Section 7.1 is charged `2m + n_E` matching computations of `n³` operations each [Kuh55]
(`n_E` = non-isolated vertices; isolated vertices are subpar without a call), and each of the
`k` steps of a run `m + n` operations. "Strongly polynomial" is stated in both parts with one
absolute constant `C` chosen before the instance: (1) every run prefix of `k` steps from an
initial state costs at most `C · m · n³` (independent of the weights; in particular every run is
finite); (2) for rational weights and a rational initial core imputation, every profit and every
clock value of the run is rational of bit size at most `C · (L + 1)^C`, `L` the input bit size. -/
theorem theorem_9 : ∃ C : ℕ, ∀ (U V : Type) [Fintype U] [Fintype V] (a : U → V → ℝ),
    (∀ i j, 0 ≤ a i j) →
    ∀ (f : ℕ → AlgState U V) (k : ℕ), IsInitial .up a (f 0) →
      (∀ t < k, LeximinStep a (f t) (f (t + 1))) →
      runCost a k ≤ C * numEdges a * numVertices U V ^ 3 ∧
      ∀ (aq : U → V → ℚ) (p0 : (U → ℚ) × (V → ℚ)), (∀ i j, a i j = (aq i j : ℝ)) →
        (f 0).pay = ((fun i => (p0.1 i : ℝ)), (fun j => (p0.2 j : ℝ))) →
        ∀ t ≤ k,
          (∀ x, ∃ q : ℚ, profit (f t).pay x = (q : ℝ) ∧
            bitSize q ≤ C * (inputBitSize aq p0 + 1) ^ C) ∧
          ∃ q : ℚ, (f t).clock = (q : ℝ) ∧ bitSize q ≤ C * (inputBitSize aq p0 + 1) ^ C := by sorry

end FairCoreImputations
