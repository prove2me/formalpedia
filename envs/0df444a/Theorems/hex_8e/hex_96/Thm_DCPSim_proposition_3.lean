-- Prove2me | Theorems.hex_8e.hex_96.Thm_DCPSim_proposition_3
-- name    : DCPSim.proposition_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:32.548487+00:00
-- url     : https://prove2.me/theorems/8e96ddf6-fc74-57d3-a3c6-41e3a91ad68b
-- title:
--   Proposition 3 — the commutator of two DCP stabilizers of a nonzero vector is $\pm Z(z)$ and stabilizes it
-- statement:
--   Let $\psi$ be a nonzero vector and $g,h\in D(\psi)$. Then $[[g,h]]=ghg^{-1}h^{-1}=\varepsilon Z(z)\in D(\psi)$ (4.9) for some $\varepsilon\in\{+1,-1\}$ and $z\in\mathbb F_2^n$.
--
--   Differences from the source:
--   - encoding: F_2^n, vectors of C^{2^n}, qubits 1, …, n → Bits n = Fin n → ZMod 2, vectors Bits n → ℂ (computational-basis amplitudes), qubits Fin n (from 0); reason: Lean convention; the same objects and instances
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Proposition 3, p. 8

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

namespace DCPSim

/-- arXiv:2610.06811v1, Proposition 3, p. 8 (commutators of DCP stabilizers). Let `ψ` be a
nonzero vector and `g, h ∈ D(ψ)`. Then `[[g, h]] = ghg⁻¹h⁻¹ = εZ(z) ∈ D(ψ)` (4.9) for some
`ε ∈ {+1, −1}` and `z ∈ 𝔽₂ⁿ`. -/
theorem proposition_3 {n : ℕ} (ψ : Bits n → ℂ) (hψ : ψ ≠ 0) (g h : (Mat n)ˣ)
    (hg : g ∈ Dstab ψ) (hh : h ∈ Dstab ψ) :
    ∃ (ε : ℂ) (z : Bits n), (ε = 1 ∨ ε = -1) ∧
      ((g * h * g⁻¹ * h⁻¹ : (Mat n)ˣ) : Mat n) = ε • Zs z ∧ g * h * g⁻¹ * h⁻¹ ∈ Dstab ψ := by sorry

end DCPSim
