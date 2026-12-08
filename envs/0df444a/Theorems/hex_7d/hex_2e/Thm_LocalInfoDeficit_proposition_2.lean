-- Prove2me | Theorems.hex_7d.hex_2e.Thm_LocalInfoDeficit_proposition_2
-- name    : LocalInfoDeficit.proposition_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:35.17418+00:00
-- url     : https://prove2.me/theorems/7d2e1753-44ba-58b5-b681-3b9f084271f8
-- title:
--   Proposition 2 — $I_l(\rho)\ge N-\inf_{B\in IPB}H(\rho,B)$ and $\Delta(\rho)\le\inf_{B\in IPB}H(\rho,B)-S(\rho)$
-- statement:
--   For every state $\rho$ of a configuration with total dimension $D$, $N=\log_2D$,
--
--   $$
--   I_l(\rho)\ge N-\inf_{B\in IPB}H(\rho,B),\qquad \Delta(\rho)\le\inf_{B\in IPB}H(\rho,B)-S(\rho),
--   $$
--
--   where IPB is the set of implementable product bases and $H(\rho,B)$ is the entropy of the diagonal of $\rho$ in $B$ (eqs. (24)-(26)).
--
--   Differences from the source:
--   - reading: IPB, 'a basis in which Alice and Bob can dephase by use of CLOCC' (p. 14), the eigenbasis of PC states (p. 12) → a basis B such that some valid CLOCC protocol ending with every subsystem at one party and some unitary V give Λ(ρ) = V D_B(ρ) V† for every ρ; reason: this is what the proof uses: the dephased state has entropy H(ρ,B) (27) and its information is then localized
--   - generalization: bipartite state (Alice and Bob), qubits → any finite set of parties, any finite set of elementary subsystems of any dimensions, any allocation; reason: Section VI E (p. 17) states the result for multipartite states; the printed statement is the instance with two parties and qubit subsystems
--   - encoding: N, the number of qubits → log₂ D, D the dimension of the total space; reason: equal for qubits; the general dimension count
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Proposition 2, p. 14

import Mathlib
import Definitions.hex_b1.hex_a4.Def_LocalInfoDeficit_Deficit
import Definitions.hex_a6.hex_b9.Def_LocalInfoDeficit_BasisEntropy

open Matrix

namespace LocalInfoDeficit

/-- **Proposition 2** (arXiv:quant-ph/0410090v1, Proposition 2, p. 14). Localisable information and deficit satisfy
`Il(ρ) ≥ N − inf_{B∈IPB} H(ρ,B)` (24) and `∆(ρ) ≤ inf_{B∈IPB} H(ρ,B) − S(ρ)` (25), where
`N = log₂ D` is the number of qubits of the total space and `H(ρ,B)` the entropy of the diagonal of
`ρ` in `B` (26).

`IPB` is the set of implementable product bases w.r.t. `own` (`IsIPB`): bases in which the parties
can dephase by CLOCC, ending with everything at one party. The infimum is a real `⨅` over a
nonempty set (every product basis is an IPB) of values `≥ 0`. -/
theorem proposition_2 {P J : Type} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
    (d : J → ℕ) (own : J → P) (ρ : Matrix (Sp d) (Sp d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    Real.logb 2 (Fintype.card (Sp d)) - (⨅ W : {W : Matrix (Sp d) (Sp d) ℂ // IsIPB own W},
        basisEntropy W.1 ρ) ≤ localisable own ρ ∧
      deficit own ρ ≤ (⨅ W : {W : Matrix (Sp d) (Sp d) ℂ // IsIPB own W}, basisEntropy W.1 ρ) -
        QAlgorithms.vnEntropy ρ := by sorry

end LocalInfoDeficit
