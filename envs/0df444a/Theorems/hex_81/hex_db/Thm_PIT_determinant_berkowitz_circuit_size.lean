-- Prove2me | Theorems.hex_81.hex_db.Thm_PIT_determinant_berkowitz_circuit_size
-- name    : PIT.determinant_berkowitz_circuit_size
-- status  : Proved
-- author  : @LG
-- created : 2026-12-08T22:48:27.338775+00:00
-- url     : https://prove2.me/theorems/81db3f6a-cd4d-584a-8fb7-aad107138ffb
-- title:
--   The determinant has $O(n^4)$-size straight-line circuits (Berkowitz, 1984)
-- statement:
--   **Milestone 2.** Over every commutative ring $K$ there is a constant $c$ and a family of straight-line arithmetic circuits $C_n$ computing $\mathrm{det}_n$ with
--   $$
--   \mathrm{size}(C_n)\le c\cdot n^4+c
--   $$
--   for every $n$, including $n=0$.
--
--   Berkowitz's 1984 algorithm computes the characteristic polynomial, and hence the determinant, by a circuit of size $O(n^{3.496})$ over any commutative ring (abstract; Theorem 5). That is $O(n^4)$. The algorithm reuses intermediate matrix products, so the bound is a circuit bound. It does not give polynomial-size formulas; polynomial formula size for the determinant is a different, open question, and it is not claimed here.
--
--   The additive $c$ covers $n=0$, where $\mathrm{det}_0$ is the constant $1$ and $c\cdot n^4$ is $0$. A circuit must name an output gate, so its size is at least $1$. The previous formalization `PIT.determinant_polynomial_circuits` used the expression-tree type `PIT.ArithCircuit` and therefore asserted polynomial-size formulas, which Berkowitz does not prove.
-- source:
--   Stuart J. Berkowitz, On computing the determinant in small parallel time using a small number of processors, Information Processing Letters 18 (1984), 147-150, https://doi.org/10.1016/0020-0190(84)90018-8. Abstract: circuits of size $O(n^{3.496})$ over any commutative ring; Theorem 5, p. 149. The formal bound $c n^4+c$ is the consequence $O(n^4)$, valid at $n=0$.

import Mathlib
import Definitions.hex_a7.hex_c4.Def_PIT_StraightLineCircuit
import Definitions.hex_71.hex_45.Def_PIT_Permanent

namespace PIT

/-- Berkowitz (1984) gives straight-line arithmetic circuits for the determinant
of size $O(n^{3.496})$, hence $O(n^4)$, over any commutative ring. The formal
bound is `c * n ^ 4 + c` gates for every `n`: the additive `c` covers `n = 0`,
where `c * n ^ 4` vanishes but the constant polynomial `1` still needs a gate.
Sharing of intermediate products is allowed; a polynomial bound on formula size
is not claimed. -/
theorem determinant_berkowitz_circuit_size (K : Type) [CommRing K] :
    ∃ (c : ℕ) (C : (n : ℕ) → Circuit K (Fin n × Fin n)),
      (∀ n, Circuit.size (C n) ≤ c * n ^ 4 + c) ∧
      ∀ n, Circuit.eval (C n) = det K n := by
  sorry

end PIT
