-- Prove2me | Theorems.hex_d5.hex_d9.Thm_LocalInfoDeficit_theorem_1
-- name    : LocalInfoDeficit.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:12.062706+00:00
-- url     : https://prove2.me/theorems/d5d93815-1399-5ed6-a8ef-4292d18daad8
-- title:
--   Theorem 1 — $\Delta(\rho)\le E^{PC}_r(\rho)=\inf_{\sigma\in PC}S(\rho\|\sigma)$
-- statement:
--   For every state $\rho$, the information deficit is bounded from above by the relative entropy distance from the set of pseudo-classically correlated states:
--
--   $$
--   \Delta(\rho)\le\inf_{\sigma\in PC}S(\rho\|\sigma)\equiv E^{PC}_r(\rho).
--   $$
--
--   Differences from the source:
--   - generalization: bipartite state (Alice and Bob), qubits → any finite set of parties, any finite set of elementary subsystems of any dimensions, any allocation; reason: Section VI E (p. 17) states the result for multipartite states; the printed statement is the instance with two parties and qubit subsystems
--   - encoding: relative entropy S(ρ|σ) = trρ log ρ − trρ log σ, possibly infinite → published base-2 `qRelEntropy`, +∞ when supp ρ ⊄ supp σ, values and infima in EReal; reason: Lean convention for the extended value; same instances
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Theorem 1, p. 14

import Mathlib
import Definitions.hex_b1.hex_a4.Def_LocalInfoDeficit_Deficit
import Definitions.hex_0e.hex_75.Def_LocalInfoDeficit_PseudoClassical
import Definitions.hex_8c.hex_e3.Def_LocalInfoDeficit_Separable

open Matrix

namespace LocalInfoDeficit

/-- **Theorem 1** (arXiv:quant-ph/0410090v1, Theorem 1, p. 14; multipartite by Section VI E, p. 17). The information
deficit is bounded from above by the relative entropy distance from the set of
pseudo-classically correlated states: `∆(ρ) ≤ inf_{σ∈PC} S(ρ‖σ) ≡ E^PC_r` (23).

`PC` is the set of density matrices that are pseudo-classically correlated w.r.t. `own`; `S(ρ‖σ)`
is base 2 and `+∞` when `supp ρ ⊄ supp σ`; the bound is in `EReal`. Any finite set of parties and
any subsystem dimensions. -/
theorem theorem_1 {P J : Type} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
    (d : J → ℕ) (own : J → P) (ρ : Matrix (Sp d) (Sp d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    (deficit own ρ : EReal) ≤
      relEntDist {σ | QAlgorithms.IsDensityMatrix σ ∧ IsPC own σ} ρ := by sorry

end LocalInfoDeficit
