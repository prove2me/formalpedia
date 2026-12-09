-- Prove2me | Theorems.hex_4d.hex_55.Thm_PIT_permanent_requires_superpolynomial_circuit_size
-- name    : PIT.permanent_requires_superpolynomial_circuit_size
-- status  : Open
-- author  : @LG
-- created : 2026-12-08T22:48:51.605636+00:00
-- url     : https://prove2.me/theorems/4d55462f-b14b-5909-88d5-f3486bc3579c
-- title:
--   The permanent requires superpolynomial straight-line circuit size over fields of characteristic $\neq 2$
-- statement:
--   **The goal of this mission.** For every field $K$ of characteristic different from $2$ — the explicit hypothesis $(2:K)\neq 0$ — the permanent family has no polynomially bounded family of straight-line arithmetic circuits. Equivalently: if $(C_n)$ is any family of circuits over $K$ in the $n^2$ matrix-entry variables with $\mathrm{eval}(C_n)=\mathrm{perm}_n$ for every $n$, then the gate-count sequence $\mathrm{size}(C_n)$ is not polynomially bounded.
--
--   Size counts each gate once. A gate may be an input to many later gates, so this is circuit size (a DAG), not formula size (an expression tree). The statement is the circuit form of $\mathrm{perm}\notin\mathrm{VP}$ over fields of characteristic not $2$, not the weaker claim that the permanent has no polynomial-size formulas.
--
--   The restriction on the characteristic is necessary. Over the zero ring a single constant gate computes every polynomial. In characteristic $2$ one has $\mathrm{perm}_n=\mathrm{det}_n$, and Berkowitz's algorithm gives polynomial-size circuits for the determinant (Milestone 2).
--
--   A quantitative strengthening — more than $m^{c(\log_2 m)^{1/3}}$ gates for all large $m$ — is already a proved platform theorem, `VpVnp.main_theorem`, in an equivalent straight-line model. The goal here is the qualitative shape, stated for `PIT.Circuit`. It replaces `PIT.permanent_requires_superpolynomial_circuits_char_ne_2`, whose underlying `ArithCircuit` was an expression tree, so that its size was formula size.
-- source:
--   Qualitative form of the permanent circuit lower bound over fields of characteristic not 2. Leslie G. Valiant, The complexity of computing the permanent, Theoretical Computer Science 8 (1979), 189-201, https://doi.org/10.1016/0304-3975(79)90044-6. A quantitative strengthening is the proved platform theorem VpVnp.main_theorem.

import Mathlib
import Definitions.hex_a7.hex_c4.Def_PIT_StraightLineCircuit
import Definitions.hex_71.hex_45.Def_PIT_Permanent

namespace PIT

/-- The permanent family admits no polynomially bounded family of straight-line
arithmetic circuits over any field of characteristic not $2$. `Circuit.size`
counts each gate once, including gates that are shared, so this is a circuit-size
lower bound. The hypothesis `(2 : K) ≠ 0` excludes characteristic $2$, where the
permanent equals the determinant and therefore has polynomial-size circuits. -/
theorem permanent_requires_superpolynomial_circuit_size (K : Type) [Field K]
    (hK : (2 : K) ≠ 0) :
    ¬ ∃ (s : ℕ → ℕ) (C : (n : ℕ) → Circuit K (Fin n × Fin n)),
        IsPolyBound s ∧
        (∀ n, Circuit.size (C n) ≤ s n) ∧
        ∀ n, Circuit.eval (C n) = perm K n := by
  sorry

end PIT
