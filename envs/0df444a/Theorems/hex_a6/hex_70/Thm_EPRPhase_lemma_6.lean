-- Prove2me | Theorems.hex_a6.hex_70.Thm_EPRPhase_lemma_6
-- name    : EPRPhase.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:23:32.638433+00:00
-- url     : https://prove2.me/theorems/a6705545-0e11-5e20-942d-487a8ca9fc12
-- title:
--   Lemma 6 — for $a>1$, $0<b<1$, $aXX+bYY-ZZ$ simulates some $a'XX-b'YY-ZZ$ with $a'>1$, $0<b'<1$
-- statement:
--   Lemma 6. For any real (polynomial-time computable) $a>1$ and $0<b<1$, the local term $aXX+bYY-ZZ$ can simulate some local term $a'XX-b'YY-ZZ$ with constants $a'>1$ and $0<b'<1$ (polynomial-time computable), to inverse polynomial error.
--
--   Differences from the source:
--   - reading: "can simulate … to inverse polynomial error" (Definition 2 with §§2.1–2.3) → SimulatesInvPoly: for every target exponent c and error exponent p, a polynomial-time map to S⁺-instances with weights ≤ (n′+1)^{c′}, a rescaling (n+1)^{−c′} ≤ λ ≤ (n+1)^{c′} and shift |μ| ≤ (n+1)^{c′}, and error ((n+1)^{−p}, (n+1)^{−p}) for some isometry E; reason: the paper defines simulation of single Hamiltonians and uses it as a uniform polynomial-time reduction with ε, η = O(1/poly(n)), rescaling by a polynomial factor and identity shifts by a polynomial multiple (§2.3, p. 11; p. 15)
--   - reading: "the subspace formed by the N lowest energy eigenvectors of H_sim" → an H_sim-invariant N-dimensional subspace with no unit vector of higher energy than a unit vector orthogonal to it; reason: ambiguous when the N-th and (N+1)-th eigenvalues coincide; this admits any such spectral subspace
--   - reading: fixed real coefficients (input format unspecified) → coefficients assumed polynomial-time computable (RealPolyTime); excluded cases: non-computable reals; reason: the simulator weights are computed from them
--   - reading: some local term a′XX − b′YY − ZZ (constants a′, b′) → a′, b′ also polynomial-time computable; reason: terms of an S⁺ problem are fixed constants that later reductions compute with (same reading as for a, b); the a′, b′ of the proof are rational functions of a, b
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, Lemma 6, p. 16

import Mathlib
import Definitions.hex_0f.hex_b0.Def_EPRPhase_Pauli
import Definitions.hex_27.hex_e7.Def_EPRPhase_SPlus
import Definitions.hex_75.hex_38.Def_EPRPhase_Complexity
import Definitions.hex_0d.hex_da.Def_EPRPhase_Simulation

namespace EPRPhase

/-- Lemma 6 (arXiv:2604.13026v1, Lemma 6, p. 16). For any `a > 1`, `0 < b < 1`, the local term
`aXX + bYY − ZZ` can simulate some local term `a′XX − b′YY − ZZ` where `a′ > 1` and `0 < b′ < 1`, to
inverse polynomial error.

**Formalization Note** "`S` can simulate `T` to inverse polynomial error" is `SimulatesInvPoly S T`
(Definition 2, p. 10, with §§2.1–2.3, pp. 10–11): for every weight exponent of the target and every
error exponent `p`, a polynomial-time map sends each `T⁺`-Hamiltonian on `n` qubits to an
`S⁺`-Hamiltonian with polynomially bounded weights, a rescaling `λ > 0` and an identity shift `μ`, such
that `(λ⁻¹(H_sim − μI), E)` simulates it with error `((n+1)^{−p}, (n+1)^{−p})` for an isometry `E`.
`pauliTerm a b c = aXX + bYY + cZZ`. The real constants are assumed polynomial-time computable
(`RealPolyTime`): the paper never says how they are given, and the simulator's weights are computed
from them. The constants `a′, b′` do not depend on `n`, and the conclusion also
records that they are polynomial-time computable (as the paper's `a′, b′` of Lemma 5 are). -/
theorem lemma_6 (a b : ℝ) (ha : 1 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (ha' : RealPolyTime a) (hb' : RealPolyTime b) :
    ∃ a' b' : ℝ, 1 < a' ∧ 0 < b' ∧ b' < 1 ∧ RealPolyTime a' ∧ RealPolyTime b' ∧
      SimulatesInvPoly [twoLocal (pauliTerm a b (-1))] [twoLocal (pauliTerm a' (-b') (-1))] := by sorry

end EPRPhase
