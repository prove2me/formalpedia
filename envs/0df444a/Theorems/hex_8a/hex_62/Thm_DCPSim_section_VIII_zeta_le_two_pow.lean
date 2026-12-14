-- Prove2me | Theorems.hex_8a.hex_62.Thm_DCPSim_section_VIII_zeta_le_two_pow
-- name    : DCPSim.section_VIII_zeta_le_two_pow
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:31.607577+00:00
-- url     : https://prove2.me/theorems/8a62dae2-dd7c-51ff-9d02-219e723081b1
-- title:
--   Section VIII — $\zeta(C|0^n\rangle)\le2^h$ for a CNOT+T+H circuit with $h$ Hadamards
-- statement:
--   If $\psi=C|0^n\rangle$ is prepared by a CNOT+T+H circuit $C$ (a product of CNOT, $T$ and $H$ gates, any length) with $h$ Hadamard gates, then $\zeta(\psi)\le2^h$.
--
--   Differences from the source:
--   - encoding: F_2^n, vectors of C^{2^n}, qubits 1, …, n → Bits n = Fin n → ZMod 2, vectors Bits n → ℂ (computational-basis amplitudes), qubits Fin n (from 0); reason: Lean convention; the same objects and instances
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Section VIII, ζ(ψ) ≤ 2^h, p. 22

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab
import Definitions.hex_a5.hex_cc.Def_DCPSim_Circuit

namespace DCPSim

/-- arXiv:2610.06811v1, Section VIII, p. 22: if `ψ = C|0ⁿ⟩` is prepared by a CNOT+T+H circuit
`C` with `h` Hadamard gates, then `ζ(ψ) ≤ 2^h`. -/
theorem section_VIII_zeta_le_two_pow {n : ℕ} (gs : List (CTHGate n)) :
    dcpRank ((circuitMat CTHGate.mat gs).mulVec (ket (0 : Bits n))) ≤ 2 ^ cthHadamards gs := by sorry

end DCPSim
