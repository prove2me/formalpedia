-- Prove2me | Theorems.hex_78.hex_6f.Thm_RobustQAC0_theorem_12
-- name    : RobustQAC0.theorem_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:24:18.948487+00:00
-- url     : https://prove2.me/theorems/786fabd0-8958-51b8-a964-ef52d0eb2747
-- title:
--   Theorem 12 — $\mathrm{EX}_{n/2}$ with zero error in QAC0 from $O(n^2)$ copies; $\mathrm{EX}_{n/2}\in\mathrm{EQAC0}\circ\mathrm{NC0}$; $\mathrm{EX}^{\uparrow m}_{n/2}\in\mathrm{EQAC0}$
-- statement:
--   There are a copy count $m(n)$ with $1\le m(n)\le cn^2$ and constants $D,c$ such that:
--   1. for every even $n\ge2$ there is a QAC circuit on $m(n)n+a+1$ qubits, of depth at most $D$ and size at most $c(n+1)^c$, whose output qubit on $|x\rangle^{\otimes m(n)}|0^a\rangle|0\rangle$ measures to $\mathrm{EX}_{n/2}(x)$ with probability $1$, for every $x\in\{0,1\}^n$ (zero error from $m=O(n^2)$ classical copies);
--   2. the family $\mathrm{EX}_{N/2}$ (the language $[2|x|=N]$, which is $0$ at odd $N$) is in $\mathrm{EQAC0}\circ\mathrm{NC0}$;
--   3. for every even $n\ge2$ there is a QAC circuit of depth at most $D$ and size at most $c(n+1)^c$ that exactly decides the lifted function $\mathrm{EX}^{\uparrow m(n)}_{n/2}$ on $(\{0,1\}^n)^{m(n)}$ ($=1$ on equal blocks of weight $n/2$, $0$ on every other input), i.e. $\mathrm{EX}^{\uparrow m}_{n/2}\in\mathrm{EQAC0}$.
--
--   Differences from the source:
--   - encoding: $m=O(n^2)$ → one function $m$ with $1\le m(n)\le cn^2$, the same $m$ in clauses 1 and 3; reason: explicit uniform constant; the lift is defined for $m\ge1$ (p. 8)
--   - encoding: $\mathrm{EX}_{n/2}$ "for even $n$" in clause 2 → the language `midSlice` $N\mapsto[2|x|=N]$, equal to $\mathrm{EX}_{N/2}$ at even $N$ and identically $0$ at odd $N$; reason: a class of languages needs a value at every length; at odd $N$ no weight equals $N/2$, so $\mathrm{EX}_{N/2}=0$ there and the odd lengths are trivial
--   - reading: "$\mathrm{EX}^{\uparrow m}_{n/2}$ is in EQAC0" → for every even $n\ge2$ an exactly deciding QAC circuit on the $m(n)n$ input bits, depth $\le D$, size $\le c(n+1)^c$; reason: the lifted family is indexed by $n$; it is a language in EQAC0 as soon as the input lengths $m(n)n$ determine $n$ (the empty language at other lengths), and size polynomial in $n$ is polynomial in the input length $m(n)n\ge n$
-- source:
--   Grier, Morris, Wu, The Robustness of QAC0, arXiv:2610.02154v1, Theorem 12, p. 19

import Mathlib
import Definitions.hex_56.hex_f1.Def_RobustQAC0_Circuit
import Definitions.hex_26.hex_1a.Def_RobustQAC0_Measure
import Definitions.hex_6f.hex_13.Def_RobustQAC0_BoolFns
import Definitions.hex_82.hex_45.Def_RobustQAC0_Classes

namespace RobustQAC0

open QAlgorithms

/-- **Theorem 12**, arXiv:2610.02154v1, p. 19. There are a copy count `m(n)` with
`1 ≤ m(n) ≤ c n²` and constants `D, c` such that, for even `n ≥ 2`:
1. `EX_{n/2}` is computed with zero error in QAC0 given `m(n)` classical copies of its input:
   a QAC circuit on `m(n)·n + a + 1` qubits of depth `≤ D` and size `≤ c (n + 1)^c` whose
   output qubit on `|x⟩^{⊗m(n)}|0^a⟩|0⟩` measures to `EX_{n/2}(x)` with probability `1`;
2. `EX_{n/2} ∈ EQAC0 ∘ NC0` (the family `midSlice N x = [2|x| = N]`, which is `EX_{N/2}` at
   even `N`);
3. the lifted function `EX↑m(n)_{n/2}` on `({0,1}^n)^{m(n)}` is exactly decided by QAC circuits
   of depth `≤ D` and size `≤ c (n + 1)^c` (it is in EQAC0). -/
theorem theorem_12 :
    ∃ (m : ℕ → ℕ) (D c : ℕ),
      (∀ n : ℕ, Even n → 2 ≤ n → 1 ≤ m n ∧ m n ≤ c * n ^ 2) ∧
      (∀ n : ℕ, Even n → 2 ≤ n →
        ∃ (a : ℕ) (C : LCircuit qacGates (m n * n + a + 1)),
          C.depth ≤ D ∧ C.size ≤ c * (n + 1) ^ c ∧
          ∀ x : Qubits n, outProb a 1 C.unitary (copies (m n) x) (fun _ => midSlice n x) = 1) ∧
      InEQAC0CompNC0 midSlice ∧
      (∀ n : ℕ, Even n → 2 ≤ n →
        ∃ (a : ℕ) (C : LCircuit qacGates (m n * n + a + 1)),
          C.depth ≤ D ∧ C.size ≤ c * (n + 1) ^ c ∧
          ExactlyDecides a C.unitary (lift (midSlice n) (m n))) := by sorry

end RobustQAC0
