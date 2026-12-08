-- Prove2me | Theorems.hex_4a.hex_de.Thm_DenserPlanarSC_lemma_8
-- name    : DenserPlanarSC.lemma_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:16:03.069496+00:00
-- url     : https://prove2.me/theorems/4ade311f-115c-5759-b52f-36e8152c8b1c
-- title:
--   Lemma 8 — quantum-classical addition $\mathrm{AddC}_n$, $\mathrm{CAddC}_n$: all eight resource columns
-- statement:
--   There is one absolute constant $K$ such that for every $n$ and every classical $y$ with $1\le y<2^n$, the maps $\mathrm{AddC}_n:|x\rangle\mapsto|(x+y)\bmod2^n\rangle$ and $\mathrm{CAddC}_n:|x\rangle|\mathrm{ctrl}\rangle\mapsto|(x+y\cdot\mathrm{ctrl})\bmod2^n\rangle|\mathrm{ctrl}\rangle$ are computed (on every $x\in[0,2^n)$) by reversible circuits with the following (clean ancillae, dirty ancillae, Toffoli count):
--
--   | | Minimum Toffoli | Fewer ancilla [86] | Fewer ancilla [86] | Minimum ancilla [87] |
--   |---|---|---|---|---|
--   | $\mathrm{AddC}_n$ | $(n-3,\ 0,\ \le n-2)$ | $(3,\ 0,\ 4n\pm K)$ | $(2,\ n-2,\ 3n\pm K)$ | $(0,\ 1,\ \le8n(\log_2n-2)+K)$ |
--   | $\mathrm{CAddC}_n$ | $(n-1,\ 0,\ \le n-1)$ | $(3,\ 0,\ 4n\pm K)$ | $(2,\ n-2,\ 3n\pm K)$ | $(0,\ 1,\ \le8n(\log_2n-2)+K)$ |
--
--   Circuits use NOT, CNOT, Toffoli and measurement-based AND uncomputation (free); clean ancillae start and end in $0$, dirty ancillae are restored for every initial value. Counts $n-1,n-2,n-3$ are truncated at $0$.
--
--   Differences from the source:
--   - generalization: $x$ a non-zero $n$-bit integer → every $x\in[0,2^n)$; reason: the circuits must be correct on every register value; restricting to $x\neq0$ is the special case
--   - reading: "a quantum circuit ... using the following resources" → a reversible circuit over NOT, CNOT, Toffoli and measurement-based AND uncomputation (Toffoli cost 0) with exactly the listed numbers of clean and dirty ancilla wires, correct for every dirty-ancilla value, Toffoli count bounded; reason: the gate set of the paper's proof and of the cited constructions; ancilla wires may be left idle, so exact wire counts are upper bounds
--   - reading: exact Toffoli entries $n-2$, $n-1$ → Toffoli count at most $n-2$, $n-1$; reason: resource tables state budgets; a cheaper circuit can be padded with cancelling Toffoli pairs up to parity
--   - reading: $4n\pm O(1)$, $3n\pm O(1)$, $8n(\log_2n-2)+O(1)$ → $|t-4n|\le K$, $|t-3n|\le K$, $t\le8n(\log_2n-2)+K$ with one constant $K$ chosen before $n$ and $y$; reason: $O(1)$ is a constant independent of $n$ and of the classical $y$
--   - encoding: counts $n-3$, $n-2$, $n-1$ at small $n$ → natural-number subtraction (truncated at $0$); $\log_2$ is the real $\log_2$ ($\log_20=0$); reason: the table is meaningful for $n\ge3$; below, a negative count is read as $0$
--   - encoding: registers $|x\rangle$, $|\mathrm{ctrl}\rangle$ → little-endian bits; $\mathrm{ctrl}$ on the wire after $x$; reason: a fixed wire order changes no instance
-- source:
--   Low, Huggins, Berry, Khattar, White, Rubin, Babbush, A Denser Planar Surface Code, arXiv:2605.30455v1, Lemma 8 and its proof, p. 88

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs

set_option autoImplicit false

noncomputable section

namespace DenserPlanarSC

/-- **Lemma 8** (Quantum-classical integer addition), arXiv:2605.30455v1, p. 88 (all eight
columns of the table).

There is one absolute constant `K` such that for every `n` and every non-zero `n`-bit classical
`y` (`1 ≤ y < 2^n`), the adder `AddC_n : |x⟩ ↦ |(x + y) mod 2^n⟩` and its controlled version
`CAddC_n : |x⟩|ctrl⟩ ↦ |(x + y·ctrl) mod 2^n⟩|ctrl⟩` (correct on every `x ∈ [0, 2^n)`) have
circuits with (clean ancillae, dirty ancillae, Toffoli gates):

* `AddC_n`: `(n−3, 0, ≤ n−2)`, `(3, 0, 4n ± K)`, `(2, n−2, 3n ± K)`, `(0, 1, ≤ 8n(log₂n − 2) + K)`;
* `CAddC_n`: `(n−1, 0, ≤ n−1)`, `(3, 0, 4n ± K)`, `(2, n−2, 3n ± K)`, `(0, 1, ≤ 8n(log₂n − 2) + K)`.

Counts `n − 1`, `n − 2`, `n − 3` are truncated at `0` for small `n`. -/
theorem lemma_8 :
    ∃ K : ℝ, ∀ n y : ℕ, 1 ≤ y → y < 2 ^ n →
      (Realizable n (n - 3) 0 (fun _ => True) (addConstMap n y) (fun t => t ≤ n - 2) ∧
       Realizable n 3 0 (fun _ => True) (addConstMap n y)
         (fun t => |(t : ℝ) - 4 * n| ≤ K) ∧
       Realizable n 2 (n - 2) (fun _ => True) (addConstMap n y)
         (fun t => |(t : ℝ) - 3 * n| ≤ K) ∧
       Realizable n 0 1 (fun _ => True) (addConstMap n y)
         (fun t => (t : ℝ) ≤ 8 * n * (Real.logb 2 n - 2) + K)) ∧
      (Realizable (n + 1) (n - 1) 0 (fun _ => True) (ctrlAddConstMap n y) (fun t => t ≤ n - 1) ∧
       Realizable (n + 1) 3 0 (fun _ => True) (ctrlAddConstMap n y)
         (fun t => |(t : ℝ) - 4 * n| ≤ K) ∧
       Realizable (n + 1) 2 (n - 2) (fun _ => True) (ctrlAddConstMap n y)
         (fun t => |(t : ℝ) - 3 * n| ≤ K) ∧
       Realizable (n + 1) 0 1 (fun _ => True) (ctrlAddConstMap n y)
         (fun t => (t : ℝ) ≤ 8 * n * (Real.logb 2 n - 2) + K)) := by sorry

end DenserPlanarSC
