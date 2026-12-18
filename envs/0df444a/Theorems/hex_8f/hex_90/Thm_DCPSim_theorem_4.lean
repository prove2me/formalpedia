-- Prove2me | Theorems.hex_8f.hex_90.Thm_DCPSim_theorem_4
-- name    : DCPSim.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:47.282377+00:00
-- url     : https://prove2.me/theorems/8f902472-2cc9-5137-90c6-e84b408178c3
-- title:
--   Theorem 4 — a state is a DCP state iff it is a 3PP state
-- statement:
--   A state $\psi$ is a DCP state ($\|\psi\|=1$ and $\dim\mathrm{Fix}(D(\psi))=1$) if and only if it is a 3PP state.
--
--   Differences from the source:
--   - encoding: F_2^n, vectors of C^{2^n}, qubits 1, …, n → Bits n = Fin n → ZMod 2, vectors Bits n → ℂ (computational-basis amplitudes), qubits Fin n (from 0); reason: Lean convention; the same objects and instances
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Theorem 4, p. 13

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab
import Definitions.hex_65.hex_5c.Def_DCPSim_State3PP

namespace DCPSim

/-- arXiv:2610.06811v1, Theorem 4, p. 13. A state `ψ` is a DCP state iff it is a 3PP state. -/
theorem theorem_4 {n : ℕ} (ψ : Bits n → ℂ) : IsDCPState ψ ↔ Is3PP ψ := by sorry

end DCPSim
