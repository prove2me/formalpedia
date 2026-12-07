-- Prove2me | Theorems.hex_c2.hex_cb.Thm_PIT_determinant_polynomial_circuits
-- name    : PIT.determinant_polynomial_circuits
-- status  : Open
-- author  : @LG
-- created : 2026-12-06T10:23:55.793856+00:00
-- url     : https://prove2.me/theorems/c2cb1797-3ae6-5a5c-b649-86c3e98642bd
-- title:
--   The determinant has polynomial-size arithmetic circuits (Berkowitz, 1984)
-- statement:
--   **Milestone 2.** There is a constant $c$ and a family of arithmetic circuits $C_n$ over $K$ with $\mathrm{size}(C_n) \le c \cdot n^4$ for every $n$, such that $\mathrm{eval}(C_n) = \mathrm{det}_n$.
--
--   This is Berkowitz's algorithm, which computes the determinant of an $n \times n$ matrix over any commutative ring with polynomial-size circuits. Same variables as the permanent, sign factors added — yet polynomially easy where the permanent is conjectured hard; this contrast is the experimental fact any lower-bound technique must explain.
-- source:
--   Stuart J. Berkowitz, "On computing the determinant in small parallel time using a small number of processors", Information Processing Letters 18 (1984), 147-150, https://doi.org/10.1016/0020-0190(84)90018-8.

import Mathlib
import Definitions.hex_be.hex_7d.Def_PIT_Circuits
import Definitions.hex_71.hex_45.Def_PIT_Permanent

namespace PIT

/-- There is a constant $c$ and a family of arithmetic circuits computing
$\mathrm{det}_n$ with at most $c \cdot n^4$ gates (Berkowitz's algorithm, 1984). -/
theorem determinant_polynomial_circuits (K : Type) [CommRing K] :
    ∃ (c : ℕ) (C : (n : ℕ) → ArithCircuit K (Fin n × Fin n)),
      (∀ n, ArithCircuit.size (C n) ≤ c * n ^ 4) ∧
      ∀ n, ArithCircuit.eval (C n) = det K n := by
  sorry

end PIT
