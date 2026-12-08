-- Prove2me | Theorems.hex_cd.hex_87.Thm_LocalInfoDeficit_dsep_le_deficit
-- name    : LocalInfoDeficit.dsep_le_deficit
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:40.355267+00:00
-- url     : https://prove2.me/theorems/cd875b87-c6fd-5aa2-a57c-e475acbc7869
-- title:
--   Eq. (21) — $\Delta_{\rm sep}\le\Delta$
-- statement:
--   For every state $\rho$, the thermodynamical cost of erasing entanglement is at most the quantum deficit:
--
--   $$
--   \Delta_{\rm sep}(\rho)\le\Delta(\rho).
--   $$
--
--   So the cost of erasing all quantum correlations is no smaller than the cost of erasing entanglement.
--
--   Differences from the source:
--   - generalization: bipartite state (Alice and Bob), qubits → any finite set of parties, any finite set of elementary subsystems of any dimensions, any allocation; reason: Section VI E (p. 17) states the result for multipartite states; the printed statement is the instance with two parties and qubit subsystems
--   - encoding: ∆sep a real infimum → ∆sep in EReal; reason: Lean convention for the infimum; same instances
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Section V C, eq. (21), p. 13

import Mathlib
import Definitions.hex_b1.hex_a4.Def_LocalInfoDeficit_Deficit
import Definitions.hex_c7.hex_99.Def_LocalInfoDeficit_ErasureCost

open Matrix

namespace LocalInfoDeficit

/-- **Eq. (21)** (arXiv:quant-ph/0410090v1, Section V C, eq. (21), p. 13). Since the set of separable states is a
superset of the pseudo-classically correlated states, `∆sep ≤ ∆` (21): the cost of erasing all
quantum correlations is no smaller than the cost of erasing entanglement. -/
theorem dsep_le_deficit {P J : Type} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
    (d : J → ℕ) (own : J → P) (ρ : Matrix (Sp d) (Sp d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    erasureCost own ρ ≤ (deficit own ρ : EReal) := by sorry

end LocalInfoDeficit
