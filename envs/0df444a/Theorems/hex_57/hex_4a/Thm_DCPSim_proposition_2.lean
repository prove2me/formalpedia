-- Prove2me | Theorems.hex_57.hex_4a.Thm_DCPSim_proposition_2
-- name    : DCPSim.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:03.452093+00:00
-- url     : https://prove2.me/theorems/574ab96c-26d6-5da8-84a8-7ed94703aae4
-- title:
--   Proposition 2 — normal form $U=\omega_8^kD(s,M)X(x)$ of a DCP operator, existence and uniqueness
-- statement:
--   Every DCP operator $U\in D_n$ corresponds to a unique quadruple $(k,s,M,x)$ with $k\in\mathbb Z_8$, $s\in\mathbb Z_4^n$, $x\in\mathbb F_2^n$ and $M$ an $n\times n$ symmetric matrix over $\mathbb F_2$ with zero diagonal, such that $U=\omega_8^kD(s,M)X(x)$ (4.2), where $D(s,M)=S^{s_1}\otimes\cdots\otimes S^{s_n}\cdot\prod_{i<j}\mathrm{CZ}_{ij}^{M_{ij}}$ (4.3) and $X(x)=X^{x_1}\otimes\cdots\otimes X^{x_n}$ (4.4).
--
--   Differences from the source:
--   - encoding: F_2^n, vectors of C^{2^n}, qubits 1, …, n → Bits n = Fin n → ZMod 2, vectors Bits n → ℂ (computational-basis amplitudes), qubits Fin n (from 0); reason: Lean convention; the same objects and instances
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Proposition 2, p. 8

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups

namespace DCPSim

/-- arXiv:2610.06811v1, Proposition 2, p. 8 (normal form for DCP operators). Every DCP operator
`U` on `n` qubits corresponds to a unique quadruple `(k, s, M, x)`, `k ∈ ℤ₈`, `s ∈ ℤ₄ⁿ`,
`x ∈ 𝔽₂ⁿ`, `M` an `n × n` symmetric matrix over `𝔽₂` with zero diagonal, such that
`U = ω₈^k D(s, M) X(x)` (4.2), where `D(s, M) = S^{s₁} ⊗ ⋯ ⊗ S^{sₙ} · ∏_{i<j} CZ_{ij}^{M_{ij}}` (4.3)
and `X(x) = X^{x₁} ⊗ ⋯ ⊗ X^{xₙ}` (4.4). -/
theorem proposition_2 {n : ℕ} (U : Mat n) (hU : IsDCP U) :
    ∃! p : ZMod 8 × (Fin n → ZMod 4) × Matrix (Fin n) (Fin n) (ZMod 2) × Bits n,
      IsSymZD p.2.2.1 ∧ U = nfOp p.1 p.2.1 p.2.2.1 p.2.2.2 := by sorry

end DCPSim
