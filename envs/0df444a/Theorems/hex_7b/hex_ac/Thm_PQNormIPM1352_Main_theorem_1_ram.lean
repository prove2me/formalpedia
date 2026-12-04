-- Prove2me | Theorems.hex_7b.hex_ac.Thm_PQNormIPM1352_Main_theorem_1_ram
-- name    : PQNormIPM1352.Main.theorem_1_ram
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-04T15:12:42.720598+00:00
-- url     : https://prove2.me/theorems/7bac533c-c8db-5d2b-b357-bc04105d3945
-- title:
--   Theorem 1 (explicit-memory real RAM) — (1 − ε)-approximation of ‖A‖_{p→q} in expected time Õ(s^{3/2} log(1/ε))
-- statement:
--   Let $\|A\|_{p\to q}=\max_{\|x\|_p=1}\|Ax\|_q$. Running time is measured on the real RAM with explicit memory of `PQNormIPM1352_Main_RealRAM`: a finite program acting on real and index cells, in which every instruction, every memory access included, is charged by the interpreter, and the SDD solver of Theorem 2 is an oracle.
--
--   **Theorem 1 (on an explicit-memory real RAM).** There is a program $P$ of this machine, with a fixed input address, such that for all solver-contract constants $c_0,k_0$ there are constants $C>0$ and $k$, depending only on $c_0,k_0$, with the following property. For every SDD-solver oracle meeting the contract of Theorem 2 with $c_0,k_0$, every non-negative matrix $A\in\mathbb R^{m\times n}$ with $s$ non-zero entries given in sparse representation, all $p\ge q\ge1$ and every $\varepsilon>0$, the run of $P$ on $(A,p,q,\varepsilon)$ satisfies:
--
--   1. whenever it halts, the output cell holds a value $v$ with
--   $$(1-\varepsilon)\,\|A\|_{p\to q}\le v\le\|A\|_{p\to q};$$
--   2. its expected running time is at most
--   $$C\,(s+1)^{3/2}\,\log(m+n+s+2)^k\,\Big(1+\max\big(0,\log(1/\varepsilon)\big)\Big).$$
--   In particular the run halts with probability one.
--
--   This is the main result of the paper: a high-accuracy algorithm for the $p\to q$ norm of sparse non-negative matrices in time $\tilde O(s^{3/2}\log(1/\varepsilon))$.
--
--   **Formalization Note** The statement is existential in the program, and the program is chosen before the constants $c_0,k_0$, the oracle and the input. Item 1 is stated for every configuration that is halted and reachable with positive probability after any number of steps; the output cell is $R[0]$. Item 2 uses `expectedTime`, the supremum over $t$ of the expected cost accumulated in $t$ steps; because every step before halting costs at least one unit, a finite value implies halting with probability one. The input layout is `initConfig` with an address `base ≥ 3` chosen together with the program, so the cells below `base` other than the six input parameters are free working cells. The bound has no term growing with $m$ or $n$ beyond the logarithm, since the input is read in sparse form.
--
--   This statement is the formal version of Theorem 1 in which no cost is charged by convention. The earlier `PQNormIPM1352.Main.theorem_1` is about one fixed program written as a Lean term, whose index work is charged by `tick` nodes in the program text and not by the interpreter (observation of Yu-Fang Chen, Kai-Min Chung, Shih-Han Hung and Yi Lee).
--
--   Differences from the source:
--   - encoding: running time (no machine model in the paper) → expected cost on a real RAM with explicit real and index memory, unit-cost real arithmetic, real powers, logarithms and comparisons, and the solver of Theorem 2 as an oracle; reason: the paper fixes no model; on this machine every memory access is an instruction charged by the interpreter
--   - generalization: STSolve of Theorem 2 → every solver oracle meeting the contract of Theorem 2 with constants c₀, k₀; reason: the proof uses only Theorem 2's guarantees
--   - reading: "a (1 − ε) multiplicative approximation to ‖A‖_{p→q}" → the output v satisfies (1 − ε)‖A‖_{p→q} ≤ v ≤ ‖A‖_{p→q}; reason: the usual meaning; the algorithm's value is ‖Au‖_q/‖u‖_p for a vector u, which is at most the norm
--   - reading: expected time Õ(s^{3/2} log(1/ε)) → C(s+1)^{3/2} log(m+n+s+2)^k (1 + max(0, log(1/ε))), with C, k depending only on c₀, k₀; reason: Õ hides polylog(m, n, s) (§2.1); the additive term keeps the bound valid for ε ≥ 1
--   - encoding: the algorithm returns the vector u → the program outputs the value ‖Au‖_q/‖u‖_p (and 0 if A = 0); reason: Theorem 1 asserts an approximation of the norm
--   - weakening: Algorithm 1 as printed → existence of a program with the guarantee; reason: on a machine with explicit memory the algorithm has to be given as machine code, and the theorem's content is the guarantee; the printed algorithm, with the reading of footnote 4 for small s, is the intended witness
-- source:
--   Marco Pirazzini, Daniel Spielman, A Fast and Accurate Algorithm for the p → q Norm of Sparse Non-Negative Matrices, STOC 2027 submission #1352 (October 2026), Theorem 1, printed p. 1 (PDF p. 2); proof p. 19 (PDF p. 20)

import Mathlib
import Definitions.hex_2e.hex_27.Def_PQNormIPM1352_Main_Norms
import Definitions.hex_f0.hex_00.Def_PQNormIPM1352_Main_Sparse
import Definitions.hex_62.hex_df.Def_PQNormIPM1352_Main_Prog
import Definitions.hex_2a.hex_de.Def_PQNormIPM1352_Main_RealRAM
open scoped ENNReal

namespace PQNormIPM1352.Main

/-- **Theorem 1 on a real RAM with explicit memory** (Pirazzini–Spielman, STOC 2027 #1352, p. 1;
proof p. 19). There are a program `P` of the real RAM of `Def_PQNormIPM1352_Main_RealRAM` and an
input address `base ≥ 3` such that, for every pair of solver-contract constants `c₀, k₀`, there are
constants `C > 0` and `k` with: for every SDD-solver oracle meeting the contract of Theorem 2 with
`c₀, k₀`, every non-negative matrix `A ∈ ℝ^{m×n}` with `s` non-zero entries (sparse input, laid
out in memory from `base`), every `p ≥ q ≥ 1` and every `ε > 0`,
* in every halted configuration reachable with positive probability, the cell `R[0]` holds a value
  `v` with `(1 − ε)‖A‖_{p→q} ≤ v ≤ ‖A‖_{p→q}`;
* the expected running time is at most
  `C (s + 1)^{3/2} log(m + n + s + 2)^k (1 + max(0, log(1/ε)))`
  (in particular the run halts with probability one). -/
theorem theorem_1_ram : ∃ (P : RamProgram) (base : ℕ), 3 ≤ base ∧
    ∀ c₀ k₀ : ℕ, ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ S : Solver, SatisfiesContract S c₀ k₀ →
    ∀ (A : SparseInput) (p q ε : ℝ), 1 ≤ q → q ≤ p → 0 < ε →
      (∀ (t : ℕ), ∀ c ∈ (runSteps S P (initConfig base A p q ε) t).support, IsHalted P c →
        (1 - ε) * opNormPQ A.toMatrix p q ≤ c.R 0 ∧ c.R 0 ≤ opNormPQ A.toMatrix p q) ∧
      expectedTime S P (initConfig base A p q ε) ≤
        ENNReal.ofReal (C * ((A.s : ℝ) + 1) ^ ((3 : ℝ) / 2) *
          Real.log (A.m + A.n + A.s + 2) ^ k * (1 + max 0 (Real.log (1 / ε)))) := by sorry

end PQNormIPM1352.Main
