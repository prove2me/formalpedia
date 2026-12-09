-- Prove2me | Theorems.hex_73.hex_e4.Thm_PIT_permanent_ryser_circuit_size
-- name    : PIT.permanent_ryser_circuit_size
-- status  : Open
-- author  : @LG
-- created : 2026-12-08T22:48:01.869854+00:00
-- url     : https://prove2.me/theorems/73e478f1-4ef9-526a-8a3a-bd1fd376480f
-- title:
--   The permanent has $O(n^2 2^n)$-size straight-line circuits (Ryser, 1963)
-- statement:
--   **Milestone 1.** Over every commutative ring $K$ there is a constant $c$ and a family of straight-line arithmetic circuits $C_n$ computing $\mathrm{perm}_n$ with
--   $$
--   \mathrm{size}(C_n)\le c\cdot 2^n\cdot n^2+c
--   $$
--   for every $n$, including $n=0$.
--
--   This is Ryser's inclusion-exclusion formula, read as a circuit: each of the $2^n$ subset sums is built from the matrix entries by additions and multiplications, and shared intermediate values are counted once. The additive $c$ is the $n=0$ correction. At $n=0$ the permanent is the constant polynomial $1$, which needs one gate, while the pure monomial $c\cdot 2^n\cdot n^2$ vanishes. For $n\ge 1$ the bound is the classical $O(n^2 2^n)$.
--
--   The same shape holds for formulas, because Ryser's expression does not need sharing to meet $O(n^2 2^n)$. It is stated in the circuit model so that every complexity claim in the mission uses one notion of size.
-- source:
--   H. J. Ryser, Combinatorial Mathematics, Carus Mathematical Monographs 14, Mathematical Association of America, 1963, chapter 2 (inclusion-exclusion formula for the permanent). Direct evaluation uses $O(n^2 2^n)$ arithmetic operations.

import Mathlib
import Definitions.hex_a7.hex_c4.Def_PIT_StraightLineCircuit
import Definitions.hex_71.hex_45.Def_PIT_Permanent

namespace PIT

/-- Ryser's inclusion-exclusion formula gives straight-line arithmetic circuits
for the permanent of size $O(n^2 2^n)$ over any commutative ring. The formal
bound is `c * 2 ^ n * n ^ 2 + c` gates for every `n`; the additive `c` covers
`n = 0`, where the monomial term vanishes but `perm_0 = 1` still needs a gate. -/
theorem permanent_ryser_circuit_size (K : Type) [CommRing K] :
    ∃ (c : ℕ) (C : (n : ℕ) → Circuit K (Fin n × Fin n)),
      (∀ n, Circuit.size (C n) ≤ c * 2 ^ n * n ^ 2 + c) ∧
      ∀ n, Circuit.eval (C n) = perm K n := by
  sorry

end PIT
