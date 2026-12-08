-- Prove2me | Theorems.hex_65.hex_9c.Thm_EPRPhase_lemma_10
-- name    : EPRPhase.lemma_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:23:53.393137+00:00
-- url     : https://prove2.me/theorems/659cbe6a-d007-5290-8ec2-45658b6c6c20
-- title:
--   Lemma 10 — $\{XX,-YY-ZZ\}$ simulates the transverse-field Ising model $\{XX,Y\}$
-- statement:
--   Lemma 10. The local terms $\{XX,-YY-ZZ\}$ can simulate the local terms $\{XX,Y\}$ (the transverse-field Ising model: $\sum\alpha_{ij}X_iX_j+\sum\beta_iY_i$ with positive weights; $Y$ is a 1-local term) to inverse polynomial error.
--
--   Differences from the source:
--   - reading: "can simulate … to inverse polynomial error" (Definition 2 with §§2.1–2.3) → SimulatesInvPoly: for every target exponent c and error exponent p, a polynomial-time map to S⁺-instances with weights ≤ (n′+1)^{c′}, a rescaling (n+1)^{−c′} ≤ λ ≤ (n+1)^{c′} and shift |μ| ≤ (n+1)^{c′}, and error ((n+1)^{−p}, (n+1)^{−p}) for some isometry E; reason: the paper defines simulation of single Hamiltonians and uses it as a uniform polynomial-time reduction with ε, η = O(1/poly(n)), rescaling by a polynomial factor and identity shifts by a polynomial multiple (§2.3, p. 11; p. 15)
--   - reading: "the subspace formed by the N lowest energy eigenvectors of H_sim" → an H_sim-invariant N-dimensional subspace with no unit vector of higher energy than a unit vector orthogonal to it; reason: ambiguous when the N-th and (N+1)-th eigenvalues coincide; this admits any such spectral subspace
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, Lemma 10, p. 17

import Mathlib
import Definitions.hex_0f.hex_b0.Def_EPRPhase_Pauli
import Definitions.hex_27.hex_e7.Def_EPRPhase_SPlus
import Definitions.hex_75.hex_38.Def_EPRPhase_Complexity
import Definitions.hex_0d.hex_da.Def_EPRPhase_Simulation

namespace EPRPhase

/-- Lemma 10 (arXiv:2604.13026v1, Lemma 10, p. 17; proof in Appendix C.4, pp. 45–46). The local
terms `{XX, −YY − ZZ}` can simulate the local terms `{XX, Y}` (i.e. the TIM) to inverse polynomial
error.

**Formalization Note** "`S` can simulate `T` to inverse polynomial error" is `SimulatesInvPoly S T`
(Definition 2, p. 10, with §§2.1–2.3, pp. 10–11): for every weight exponent of the target and every
error exponent `p`, a polynomial-time map sends each `T⁺`-Hamiltonian on `n` qubits to an
`S⁺`-Hamiltonian with polynomially bounded weights, a rescaling `λ > 0` and an identity shift `μ`, such
that `(λ⁻¹(H_sim − μI), E)` simulates it with error `((n+1)^{−p}, (n+1)^{−p})` for an isometry `E`.
`pauliTerm a b c = aXX + bYY + cZZ`. The real constants are assumed polynomial-time computable
(`RealPolyTime`): the paper never says how they are given, and the simulator's weights are computed
from them. The target set mixes the 2-local `XX = pauliTerm 1 0 0` and the
1-local Pauli `Y` (`oneLocal pY`); a target Hamiltonian is `Σ α_ij X_iX_j + Σ β_i Y_i` with positive
weights. -/
theorem lemma_10 :
    SimulatesInvPoly [twoLocal (pauliTerm 1 0 0), twoLocal (pauliTerm 0 (-1) (-1))]
      [twoLocal (pauliTerm 1 0 0), oneLocal pY] := by sorry

end EPRPhase
