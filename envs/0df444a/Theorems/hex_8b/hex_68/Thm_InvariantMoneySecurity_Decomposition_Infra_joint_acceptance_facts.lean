-- Prove2me | Theorems.hex_8b.hex_68.Thm_InvariantMoneySecurity_Decomposition_Infra_joint_acceptance_facts
-- name    : InvariantMoneySecurity.Decomposition.Infra.joint_acceptance_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:22.10286+00:00
-- url     : https://prove2.me/theorems/8b68d3f3-d2a1-53c6-9d15-4259da4adf1b
-- title:
--   Joint acceptance: positivity, marginal bound, and product rule
-- statement:
--   Fix an invariant money scheme at security parameter $n$, a serial number $p$ and a round count $r\ge0$, and let
--   $$E=\Pi_{P_p}\widehat B^{2r}\Pi_{P_p}$$
--   be the accepting effect of the verifier (equation (5)), where $\widehat B$ is the lazy walk and $\Pi_{P_p}$ the projector onto the level set of $p$. For an operator $\rho$ on two $n$-qubit registers the joint acceptance is $\operatorname{Tr}[(E\otimes E)\rho]$, and the acceptance of an operator $\sigma$ on one register is $\operatorname{Acc}_p(\sigma)=\operatorname{Tr}[E\sigma]$ (real parts are taken throughout).
--
--   1. For every positive semidefinite $\rho$ on $2n$ qubits,
--   $$0\le\operatorname{Tr}[(E\otimes E)\rho]\le\operatorname{Acc}_p(\operatorname{Tr}_2\rho),$$
--   where $\operatorname{Tr}_2$ is the partial trace over the second register.
--   2. For all Hermitian $\sigma,\tau$ on $n$ qubits,
--   $$\operatorname{Tr}[(E\otimes E)(\sigma\otimes\tau)]=\operatorname{Acc}_p(\sigma)\operatorname{Acc}_p(\tau).$$
--
--   Part 1 says that both registers passing is no more likely than the first register passing; part 2 says that independent outputs pass independently. Both are used in the proof of Theorem 6.5.
--
--   **Formalization Note** The joint acceptance is `FiniteScheme.jointAcceptance`, the acceptance is `FiniteScheme.acceptance`, and the tensor product and partial trace are `kronSplit` and `firstMarginal` from the definition `InvariantMoneySecurity_Decomposition_RegisterOps`.
-- source:
--   Schmiedel and Yu, Anchoring the Security of Invariant Quantum Money, STOC 2027 submission #164, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/164.pdf, Definition 2.4 (p. 9), equation (5) (p. 8), and the proof of Theorem 6.5 (p. 28)

import Definitions.hex_36.hex_6d.Def_InvariantMoneySecurity_Decomposition_RegisterOps
set_option autoImplicit false
open scoped ComplexOrder

namespace InvariantMoneySecurity.Decomposition.Infra
open InvariantMoneySecurity.Decomposition

/-- Joint acceptance of two registers: it is nonnegative and at most the acceptance probability
of the first register alone, and on a product of Hermitian operators it factorizes. -/
theorem joint_acceptance_facts {n : ℕ} (D : FiniteScheme n) (p : Bits D.serialBits) (r : ℕ) :
    (∀ ρ : Matrix (Bits (n + n)) (Bits (n + n)) ℂ, ρ.PosSemidef →
      0 ≤ D.jointAcceptance p r ρ ∧
      D.jointAcceptance p r ρ ≤ D.acceptance p r (firstMarginal ρ)) ∧
    (∀ σ τ : Matrix (Bits n) (Bits n) ℂ, σ.IsHermitian → τ.IsHermitian →
      D.jointAcceptance p r (kronSplit σ τ) = D.acceptance p r σ * D.acceptance p r τ) := by sorry

end InvariantMoneySecurity.Decomposition.Infra
