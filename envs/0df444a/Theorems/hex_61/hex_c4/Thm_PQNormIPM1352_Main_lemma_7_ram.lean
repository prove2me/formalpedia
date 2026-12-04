-- Prove2me | Theorems.hex_61.hex_c4.Thm_PQNormIPM1352_Main_lemma_7_ram
-- name    : PQNormIPM1352.Main.lemma_7_ram
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-04T16:24:48.798571+00:00
-- url     : https://prove2.me/theorems/61c4fe5f-e35d-50ea-b4ee-b095c57d1ff0
-- title:
--   Lemma 7, running time on an explicit-memory real RAM — the analytic center is computed in $O(s)$ steps
-- statement:
--   Let $p\ge q>1$ and let a sparsity pattern with $s$ entries in an $m\times n$ matrix be preprocessed (every row and every column contains an entry). Let $x_0=(z_0,y_0,\gamma_0)$ be the point of Lemma 7,
--
--   $$
--   z_0(i)=\frac{(1+1/q^*)\,d_i}{1+(1+1/q^*)\,s},\qquad y_0(j)=\frac{(1+1/p)\,e_j}{1+(1+1/p)\,s},\qquad \gamma_0=0,
--   $$
--
--   where $d_i$ and $e_j$ are the numbers of entries in row $i$ and column $j$, and $q^*$ is the conjugate exponent of $q$.
--
--   **Statement.** There is one program for the real RAM with explicit memory, one input address and one constant $C$ such that, for every such pattern given in memory, the run costs at most
--
--   $$
--   C\,(s+1)
--   $$
--
--   and halts with the output vector equal to $x_0$.
--
--   This is the running-time claim of Lemma 7 ("computed in time $O(s)$") on the machine used by the mission's goal, in which the interpreter charges every instruction, memory accesses included. The milestone Lemma 7 states the same claim for a fixed program of an earlier term language, where index work is charged by `tick` nodes in the program text; an audit by Yu-Fang Chen, Kai-Min Chung, Shih-Han Hung and Yi Lee showed that the interpreter of that language cannot check that every access is charged. The analytic part of Lemma 7 (that $x_0$ is the unique minimizer of the barrier) does not depend on the machine and stays in the milestone Lemma 7.
--
--   Differences from the source:
--   - encoding: "computed in time $O(s)$" → a program of the real RAM of the definition `PQNormIPM1352_Main_RealRAM` with the layout of `PQNormIPM1352_Main_RealRAMLayout`; every configuration reachable with positive probability has accumulated cost at most $C(s+1)$, and every halted one has output $x_0$. Since each step of a non-halted configuration costs at least one unit, the cost bound implies halting.
--   - encoding: the program and the address are fixed before the solver oracle, the pattern and $p,q$; the solver is not needed for this lemma but is a parameter of the machine.
-- source:
--   Marco Pirazzini, Daniel Spielman, A Fast and Accurate Algorithm for the p → q Norm of Sparse Non-Negative Matrices, STOC 2027 submission #1352 (October 2026), Lemma 7, p. 9

import Mathlib
import Definitions.hex_f8.hex_ce.Def_PQNormIPM1352_Main_Barrier
import Definitions.hex_2a.hex_de.Def_PQNormIPM1352_Main_RealRAM
import Definitions.hex_11.hex_5e.Def_PQNormIPM1352_Main_RealRAMLayout

namespace PQNormIPM1352.Main

/-- **Lemma 7, time clause, on the real RAM with explicit memory** (Pirazzini–Spielman, STOC 2027
#1352, p. 9: the analytic center `x₀` "can be computed in time `O(s)`"). There are a program `Q`
of the real RAM, an input address `base ≥ 4` and a constant `C` such that for every solver oracle,
every preprocessed pattern with `s` entries and every `p ≥ q > 1`, started from the layout
`subConfig` (pattern in memory, all other inputs `0`):
* every configuration reachable with positive probability has accumulated cost at most
  `C (s + 1)` (so the run halts within that many steps);
* in every halted reachable configuration the output vector is exactly `x₀ = initPoint`. -/
theorem lemma_7_ram : ∃ (Q : RamProgram) (base : ℕ) (C : ℝ), 4 ≤ base ∧
    ∀ (S : Solver) {m n s : ℕ} (P : SparsePattern m n s), P.Preprocessed →
    ∀ p q : ℝ, 1 < q → q ≤ p →
      ∀ (t : ℕ), ∀ c ∈ (runSteps S Q (subConfig base P (fun _ => 0) 0 p q 0 0) t).support,
        (c.cost : ℝ) ≤ C * (s + 1) ∧
        (IsHalted Q c → outVec c (m + n + s) = P.initPoint p q) := by sorry

end PQNormIPM1352.Main
