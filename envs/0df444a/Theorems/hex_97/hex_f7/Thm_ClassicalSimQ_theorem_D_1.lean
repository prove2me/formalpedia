-- Prove2me | Theorems.hex_97.hex_f7.Thm_ClassicalSimQ_theorem_D_1
-- name    : ClassicalSimQ.theorem_D_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:39.904477+00:00
-- url     : https://prove2.me/theorems/97f74b8c-28c0-5de1-9893-3af0000a3a05
-- title:
--   Theorem D.1 — qutrit communication is exactly simulable with $d_C<2^{357}$
-- statement:
--   There exist a shared-randomness space $\Lambda$ with distribution $\mu$, an encoder $p_A$ and decoders $p_B$ (Definition A.1, including the measurability conditions) that reproduce
--   $$
--   p_Q(b\mid\rho,M)=\operatorname{tr}(M_b\rho)
--   $$
--   for every qutrit state $\rho$ and every finite-outcome qutrit POVM $M$, with classical message dimension
--   $$
--   d_C<2^{357}.
--   $$
--   Thus 357 one-way classical bits suffice to simulate qutrit communication, and $C_{\mathrm{cl}}(3)<2^{357}$.
--
--   Together with Theorem B.1 this places the transition from finite to infinite exact classical communication cost between dimensions three and four.
--
--   Differences from the source:
--   - encoding: shared randomness on an arbitrary probability space $(\Lambda,\Sigma_\Lambda,\mu)$ → $\Lambda$ a type in an arbitrary universe $u$ with a σ-algebra and a probability measure; reason: every probability space has a carrier type; the statement holds in every universe
--   - encoding: outcome and message sets $[n]=\{1,\dots,n\}$, $[d_C]$ → `Fin n`, `Fin dC` (0-based); reason: relabelling; same instances
-- source:
--   de Gois, Santos & Vieira, Quantum communication and Bell nonlocality require infinite classical communication to simulate, arXiv:2609.04182v1, Theorem D.1, p. 41, Eqs. (297)-(298)

import Mathlib
import Definitions.hex_d8.hex_85.Def_ClassicalSimQ_Sim

namespace ClassicalSimQ

universe u

/-- **Theorem D.1** (finite classical communication cost of simulating qutrit communication;
de Gois, Santos and Vieira, arXiv:2609.04182v1, p. 41, Eq. (298)). There are a shared-randomness
space, an encoder and decoders (Definition A.1, with the measurability conditions (51)–(52))
reproducing `tr(M_b ρ)` for every qutrit state `ρ` and every finite-outcome qutrit POVM `M`, with
classical message dimension `d_C < 2^357`; so 357 one-way classical bits suffice. -/
theorem theorem_D_1 : ∃ dC : ℕ, dC < 2 ^ 357 ∧ Sim.{u} 3 dC := by sorry

end ClassicalSimQ
