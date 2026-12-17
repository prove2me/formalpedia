-- Prove2me | Theorems.hex_d5.hex_30.Thm_FairCoreImputations_theorem_10
-- name    : FairCoreImputations.theorem_10
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:47:50.736516+00:00
-- url     : https://prove2.me/theorems/d5306c9c-3d21-5453-b562-6a19c17f42ee
-- title:
--   Theorem 10 — Algorithm 2 computes the leximax core imputation in strongly polynomial time (corrected: leximax = lexicographically smallest)
-- statement:
--   There is an absolute constant $C$ such that for every assignment game and every initial state of Algorithm 2: (1) Algorithm 2 has no infinite run; (2) every reachable state from which no step is possible has halted, and its imputation is the leximax core imputation (decreasingly sorted essential profits, lexicographically smallest over the core); (3) every run prefix of $k$ steps costs at most $C\,m\,n^3$ in the cost model `runCost`; (4) for rational inputs all profits and clock values are rational of bit size at most $C(L+1)^C$.
--
--   Differences from the source:
--   - correction: Definition 11: leximax = the lexicographically largest decreasingly sorted list → the lexicographically smallest one; reason: typo: the introduction (PDF 2: 'minimizing the largest share, then the second largest') and Examples 1 and 3 (leximax maximum 70 < leximin maximum 100) fix 'smallest'; with 'largest' the notion would maximize the top profit, which Algorithm 2 does not do
--   - correction: Algorithm 2, Step 2(a): '∃C ∈ Bin s.t. min(C) = Ω' → max(C) = Ω; reason: typo: Section 9 item 3 says Definition 23 (max(C)) replaces Definition 18 (min(C)); with min(C) a Bin component would never meet the lowered clock at its maximum
--   - reading: Max-Sub1/2/3, valid components and legitimate edges 'change appropriately' → the same rules with max(C), the lowered clock and the decreasing side of Algorithm 2; reason: Section 9 items 3–5 give only the substitutions
--   - reading: the steps the pseudocode leaves open: the scope of the Step 2(d) cleanup, Min-Sub1's set S ('C_i has min in right(C_i)'), Min-Sub3 ('p together with the edge (i, j)', silent on the Frozen or Fully-Repaired component C′), and whether a legitimate edge may join a component to itself → the cleanup removes every subpar T-edge with an endpoint in Bin, S also contains descendants with min on both sides, Min-Sub3 also contains C′ (which keeps its status), and a legitimate edge joins two different components (FairCoreImputations.Algorithm); reason: these readings keep every Bin component a single fundamental component and keep Frozen components in Frozen (Figure 3, Section 7.4); a descendant with min on both sides left out of S would return to Bin and be reactivated and fully repaired at the same clock value, so no profit changes
--   - encoding: 'strongly polynomial; in particular, in time O(mn^3)' → an absolute C with runCost a k ≤ C·m·n^3 for every run prefix of k steps, and bit size ≤ C·(L+1)^C for every profit and clock value when the weights and the initial imputation are rational; reason: the paper fixes no machine model: runCost charges Section 7.1's 2m + n_E matching calls at n^3 operations each [Kuh55] and m + n operations per event or clock step; both clauses of 'strongly polynomial' are stated
--   - generalization: rational weights → real weights for clauses (1)–(3); reason: rational instances are a special case
--   - encoding: graphs on arbitrary finite vertex sets → finite types in Type (universe 0); reason: every finite instance has an isomorphic copy there
--   - encoding: graph G = (U, V, E) with positive edge weights → matrix a : U → V → ℝ, a ≥ 0, with E = {(i, j) | a i j > 0}; reason: a bijection between instances (a = w on E, 0 off E); pairs of weight 0 change no matching weight
-- source:
--   Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Theorem 10, p. 32 (PDF 33)

import Mathlib
import Definitions.hex_fb.hex_a6.Def_AssignmentGame_CoreLP_Game
import Definitions.hex_1b.hex_09.Def_FairCoreImputations_Basic
import Definitions.hex_27.hex_d6.Def_FairCoreImputations_Algorithm

namespace FairCoreImputations

open Finset AssignmentGame.CoreLP

/-- Vazirani, Fair Core Imputations for the Assignment Game, arXiv:2402.11437v6, Theorem 10,
p. 32 (PDF 33): Algorithm 2 computes the leximax core imputation in strongly polynomial time;
in particular, in time `O(m n³)`.

**Formalization Note.** Algorithm 2 is `LeximaxStep` (the same transition system as
Algorithm 1 with the clock lowered, `max(C)` of Definition 23 for `min(C)`, opposite rotations,
Max-Sub1/2/3; Step 2(a) of the printed pseudocode says `min(C) = Ω`, read as `max(C) = Ω` per
Section 9 item 3). Correctness for every run from every initial state: no infinite run, and a
reachable state with no further step has halted with the leximax core imputation
(Definition 11 with "lexicographically smallest", the repaired reading). Complexity, with the
cost model and the absolute constant `C` of Theorem 9: (1) `runCost ≤ C · m · n³` for every run
prefix; (2) polynomial bit sizes of all profits and clock values for rational inputs. -/
theorem theorem_10 : ∃ C : ℕ, ∀ (U V : Type) [Fintype U] [Fintype V] (a : U → V → ℝ),
    (∀ i j, 0 ≤ a i j) → ∀ s0 : AlgState U V, IsInitial .down a s0 →
    (¬ ∃ f : ℕ → AlgState U V, f 0 = s0 ∧ ∀ n, LeximaxStep a (f n) (f (n + 1))) ∧
    (∀ s, Relation.ReflTransGen (LeximaxStep a) s0 s → (¬ ∃ s', LeximaxStep a s s') →
      Halted s ∧ IsLeximaxCore a s.pay) ∧
    ∀ (f : ℕ → AlgState U V) (k : ℕ), f 0 = s0 →
      (∀ t < k, LeximaxStep a (f t) (f (t + 1))) →
      runCost a k ≤ C * numEdges a * numVertices U V ^ 3 ∧
      ∀ (aq : U → V → ℚ) (p0 : (U → ℚ) × (V → ℚ)), (∀ i j, a i j = (aq i j : ℝ)) →
        s0.pay = ((fun i => (p0.1 i : ℝ)), (fun j => (p0.2 j : ℝ))) →
        ∀ t ≤ k,
          (∀ x, ∃ q : ℚ, profit (f t).pay x = (q : ℝ) ∧
            bitSize q ≤ C * (inputBitSize aq p0 + 1) ^ C) ∧
          ∃ q : ℚ, (f t).clock = (q : ℝ) ∧ bitSize q ≤ C * (inputBitSize aq p0 + 1) ^ C := by sorry

end FairCoreImputations
