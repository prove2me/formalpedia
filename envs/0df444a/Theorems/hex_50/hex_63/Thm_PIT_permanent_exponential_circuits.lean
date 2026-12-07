-- Prove2me | Theorems.hex_50.hex_63.Thm_PIT_permanent_exponential_circuits
-- name    : PIT.permanent_exponential_circuits
-- status  : Open
-- author  : @LG
-- created : 2026-12-06T10:23:19.447396+00:00
-- url     : https://prove2.me/theorems/506387b2-31e6-579e-96a0-12118b9c9ba6
-- title:
--   The permanent has $O(n^2 2^n)$-size arithmetic circuits (Ryser, 1963)
-- statement:
--   **Milestone 1.** There is a constant $c$ and a family of arithmetic circuits $C_n$ over $K$ with $\mathrm{size}(C_n) \le c \cdot 2^n \cdot n^2$ for every $n$, such that $\mathrm{eval}(C_n) = \mathrm{perm}_n$.
--
--   This is Ryser's inclusion–exclusion formula for the permanent: the exponential upper bound that the mission's superpolynomial lower-bound goal must beat, and the reason a naive "the permanent is huge" intuition fails.
-- source:
--   H. J. Ryser, "Combinatorial Mathematics", Carus Mathematical Monographs 14, Mathematical Association of America, 1963 (Ryser formula for the permanent, inclusion-exclusion, ch. 2).

import Mathlib
import Definitions.hex_be.hex_7d.Def_PIT_Circuits
import Definitions.hex_71.hex_45.Def_PIT_Permanent

namespace PIT

/-- There is a constant $c$ and a family of arithmetic circuits computing
$\mathrm{perm}_n$ with at most $c \cdot 2^n \cdot n^2$ gates (Ryser's formula,
1963). -/
theorem permanent_exponential_circuits (K : Type) [CommRing K] :
    ∃ (c : ℕ) (C : (n : ℕ) → ArithCircuit K (Fin n × Fin n)),
      (∀ n, ArithCircuit.size (C n) ≤ c * 2 ^ n * n ^ 2) ∧
      ∀ n, ArithCircuit.eval (C n) = perm K n := by
  sorry

end PIT
