-- Prove2me | Theorems.hex_af.hex_41.Thm_ClassicalSimQ_theorem_B_1
-- name    : ClassicalSimQ.theorem_B_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:26.707935+00:00
-- url     : https://prove2.me/theorems/af41b9b3-1820-547d-b9ae-589197f298b8
-- title:
--   Theorem B.1 — $C_{\mathrm{cl}}(d_Q)=\infty$ for every $d_Q\ge4$
-- statement:
--   The exact classical communication cost of ququart communication is infinite:
--   $$
--   C_{\mathrm{cl}}(4)=\infty,
--   $$
--   and consequently
--   $$
--   C_{\mathrm{cl}}(d_Q)=\infty\qquad\text{for every } d_Q\ge4.
--   $$
--   That is, for no finite message dimension $d_C$ is there a probability space of shared randomness, an encoder and measurable decoders (Definition A.1) that reproduce $\operatorname{tr}(\rho M_b)$ for every $d_Q$-dimensional state $\rho$ and every finite-outcome POVM $M$.
--
--   This is the paper's main result: one-way classical communication cannot exactly simulate quantum communication of dimension four or more with any finite alphabet, even with unlimited shared randomness, in contrast with the qubit case and with the finite qutrit bound of Theorem D.1.
--
--   Differences from the source:
--   - encoding: $C_{\mathrm{cl}}(d_Q)=\inf\{d_C\in\mathbb N:\dots\}$, $=\infty$ for the empty set → `sInf` in `ℕ∞` (with `sInf ∅ = ⊤`); reason: the source's convention; same values
--   - encoding: shared randomness on an arbitrary probability space $(\Lambda,\Sigma_\Lambda,\mu)$ → $\Lambda$ a type in an arbitrary universe $u$ with a σ-algebra and a probability measure; reason: every probability space has a carrier type; the statement holds in every universe
--   - encoding: outcome and message sets $[n]=\{1,\dots,n\}$, $[d_C]$ → `Fin n`, `Fin dC` (0-based); reason: relabelling; same instances
-- source:
--   de Gois, Santos & Vieira, Quantum communication and Bell nonlocality require infinite classical communication to simulate, arXiv:2609.04182v1, Theorem B.1, p. 16 (restated with proof on pp. 18-20), Eqs. (67)-(68)

import Mathlib
import Definitions.hex_48.hex_99.Def_ClassicalSimQ_Ccl

namespace ClassicalSimQ

universe u

/-- **Theorem B.1** (no finite classical simulation for `d_Q ≥ 4`; de Gois, Santos and Vieira,
arXiv:2609.04182v1, p. 16, Eqs. (67)–(68)). The exact classical communication cost of ququart
communication is infinite, `C_cl(4) = ∞`, and consequently `C_cl(d_Q) = ∞` for every `d_Q ≥ 4`:
no probability space of shared randomness (in any universe), no finite message dimension and no
measurable encoder/decoders reproduce `tr(ρ M_b)` for all states and all finite-outcome POVMs. -/
theorem theorem_B_1 : Ccl.{u} 4 = ⊤ ∧ ∀ dQ : ℕ, 4 ≤ dQ → Ccl.{u} dQ = ⊤ := by sorry

end ClassicalSimQ
