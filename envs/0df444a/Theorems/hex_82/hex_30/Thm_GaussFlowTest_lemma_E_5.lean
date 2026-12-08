-- Prove2me | Theorems.hex_82.hex_30.Thm_GaussFlowTest_lemma_E_5
-- name    : GaussFlowTest.lemma_E_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:31:28.519697+00:00
-- url     : https://prove2.me/theorems/82302225-c4aa-5ce0-a2dd-165329a6c6a1
-- title:
--   Lemma E.5 — $R_{S,2}(\psi)=0$ iff $\psi$ is a Slater determinant (any particle number); $P_{S,2}$ is swap invariant
-- statement:
--   For every $n$ and every unit $\psi$ of fermionic Fock space, $R_{S,2}(\psi)=0$ iff $\psi\in S$, the Slater determinants of all particle numbers (Definition E.3), where $P_{S,2}$ projects onto $\ker J^2$ (Definition E.4; $c_{j,1}=a_j\otimes I$, $c_{j,2}=\Pi\otimes a_j$). The subspace $\operatorname{ran}P_{S,2}$ is invariant under the ordinary swap of the two copies.
--
--   Differences from the source:
--   - encoding: invariance of $P_{S,2}$ under the ordinary swap → `PermInvariant (testS2 n)` (the permutations of two copies are the identity and the swap); reason: same statement
-- source:
--   arXiv:2609.40270v1, Lemma E.5, p. 47

import Definitions.hex_6f.hex_64.Def_GaussFlowTest_Fermion
import Definitions.hex_e3.hex_c6.Def_GaussFlowTest_Basic

namespace GaussFlowTest

open GaussTesting FermiCap.Gaussian Asymptotics
/-- **Lemma E.5** (exact Slater criterion), arXiv:2609.40270v1, p. 47.
For every unit `ψ` of fermionic Fock space, `R_{S,2}(ψ) = 0` iff `ψ ∈ S` (no particle-number promise),
and `P_{S,2}` is invariant under the ordinary swap of the two copies. -/
theorem lemma_E_5 (n : ℕ) :
    (∀ ψ : Ell2 (Qubits n), ‖ψ‖ = 1 → (rejProb (testS2 n) ψ = 0 ↔ ψ ∈ slaterSet n)) ∧
      PermInvariant (testS2 n) := by sorry

end GaussFlowTest
