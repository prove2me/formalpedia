-- Prove2me | Theorems.hex_79.hex_38.Thm_LocalInfoDeficit_proposition_1
-- name    : LocalInfoDeficit.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:35.920234+00:00
-- url     : https://prove2.me/theorems/7938c3e9-610d-5123-9b41-7621370b1257
-- title:
--   Proposition 1 — $\Delta=\inf_P(S(\rho')-S(\rho))$ over CLOCC protocols reaching a PC state
-- statement:
--   For every state $\rho$,
--
--   $$
--   \Delta(\rho)=\inf_P\big(S(\rho')-S(\rho)\big),
--   $$
--
--   the infimum over all CLOCC protocols $P$ that transform $\rho$ into a pseudo-classically correlated state $\rho'$ (PC with respect to the protocol's final allocation).
--
--   Differences from the source:
--   - generalization: bipartite state (Alice and Bob), qubits → any finite set of parties, any finite set of elementary subsystems of any dimensions, any allocation; reason: Section VI E (p. 17) states the result for multipartite states; the printed statement is the instance with two parties and qubit subsystems
--   - encoding: infimum of real numbers → infimum in EReal of the real values; reason: avoids a junk value on an empty index set; for a state the set is nonempty, so the infimum is the real one
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Proposition 1, p. 13

import Mathlib
import Definitions.hex_b1.hex_a4.Def_LocalInfoDeficit_Deficit
import Definitions.hex_0e.hex_75.Def_LocalInfoDeficit_PseudoClassical

open Matrix

namespace LocalInfoDeficit

/-- **Proposition 1** (arXiv:quant-ph/0410090v1, Proposition 1, p. 13). The quantum deficit is
`∆ = inf_P (S(ρ′) − S(ρ))` (20), where the infimum is taken over all CLOCC protocols that transform
the initial state `ρ` into a pseudo-classically correlated state `ρ′` (PC w.r.t. the protocol's
final allocation). The infimum is in `EReal`. -/
theorem proposition_1 {P J : Type} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
    (d : J → ℕ) (own : J → P) (ρ : Matrix (Sp d) (Sp d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    (deficit own ρ : EReal) =
      ⨅ l : {l : Protocol P d // l.Valid own ∧ IsPC (l.finalOwn own) (l.run ρ)},
        ((QAlgorithms.vnEntropy (l.1.run ρ) - QAlgorithms.vnEntropy ρ : ℝ) : EReal) := by sorry

end LocalInfoDeficit
