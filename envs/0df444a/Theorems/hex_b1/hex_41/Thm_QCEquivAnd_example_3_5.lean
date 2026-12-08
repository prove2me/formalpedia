-- Prove2me | Theorems.hex_b1.hex_41.Thm_QCEquivAnd_example_3_5
-- name    : QCEquivAnd.example_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:54.03727+00:00
-- url     : https://prove2.me/theorems/b1412499-2de7-5e72-92f5-55b5cbe51071
-- title:
--   Example 3.5 — $\mathrm{spar}(\mathrm{Or}_n)=2^n-1$ and a depth-$n$ max-degree tree
-- statement:
--   For every $n$, the function $\mathrm{Or}_n(x_1,\dots,x_n)$ has sparsity
--   $$\mathrm{spar}(\mathrm{Or}_n)=2^n-1,$$
--   and the family $D$ of all restrictions $\rho:\{x_1,\dots,x_n\}\to\{0,*\}$ is a semi-adaptive restriction tree of depth $n$ with core variables $V=\{x_1,\dots,x_n\}$ which is a max-degree restriction tree for $\mathrm{Or}_n$: for every $\rho\in D$, $\deg(\mathrm{Or}_n|_\rho)=|\rho^{-1}(*)|$.
--
--   $\mathrm{Or}_n\circ\mathrm{And}_2$ is Set Intersection, the model case of the lifting argument.
--
--   Differences from the source:
--   - reading: deg(Q|ρ) when Q|ρ is the zero polynomial (max of an empty set) → deg(0) = 0 (`MLPoly.deg` is the supremum in ℕ); reason: Example 3.5 (p. 10) states deg(Or_n|ρ) = |ρ⁻¹(∗)| = 0 for the all-zero ρ ∈ D, where Or_n|ρ = 0, so the paper reads the degree of the zero polynomial as 0
--   - encoding: Definition 3.2 for a nonzero polynomial Q → IsMaxDegree defined for every Q; reason: at n = 0, Or_0 is the zero polynomial and the clause holds by the degree convention; no instance with n ≥ 1 changes
-- source:
--   S. K. Bhattacharya, F. Byramji, A. Chattopadhyay, Y. Dahiya, S. Lovett, Quantum–Classical Equivalence for And-Functions, arXiv:2606.03249v1, p. 10, Example 3.5

import Mathlib
import Definitions.hex_f0.hex_85.Def_QCEquivAnd_Gates

namespace QCEquivAnd

/-- Example 3.5 (arXiv:2606.03249v1, p. 10): `spar(Or_n) = 2^n − 1`, and the family `D` of all
restrictions `{x₁,…,x_n} → {0, ∗}` is a semi-adaptive restriction tree of depth `n` with core
variables `{x₁,…,x_n}`, and it is a max-degree restriction tree for `Or_n`. -/
theorem example_3_5 (n : ℕ) :
    spar (orFn n) = 2 ^ n - 1 ∧
    IsSemiAdaptiveTree n (orTree n) ∧ coreVars (orTree n) = Finset.univ ∧
    IsMaxDegTree (toPoly (boolFn (orFn n))) (orTree n) := by sorry

end QCEquivAnd
