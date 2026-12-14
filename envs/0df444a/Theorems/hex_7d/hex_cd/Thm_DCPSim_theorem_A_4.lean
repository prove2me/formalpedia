-- Prove2me | Theorems.hex_7d.hex_cd.Thm_DCPSim_theorem_A_4
-- name    : DCPSim.theorem_A_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:58:40.564578+00:00
-- url     : https://prove2.me/theorems/7dcd35b6-88b6-57cd-8791-380f98d27303
-- title:
--   Theorem A.4 — $\Delta_vd=2r_v+4\ell_v$ for a Clifford phase polynomial $d$
-- statement:
--   Let $d:\mathbb F_2^n\to\mathbb Z_8$ be a Clifford phase polynomial. For every $v\in\mathbb F_2^n$ there are $r_v\in\mathbb Z_4$ and a linear function $\ell_v:\mathbb F_2^n\to\mathbb F_2$ with $\Delta_vd(x)=2r_v+4\ell_v(x)\pmod 8$ (A.9).
--
--   Differences from the source:
--   - encoding: F_2^n, vectors of C^{2^n}, qubits 1, …, n → Bits n = Fin n → ZMod 2, vectors Bits n → ℂ (computational-basis amplitudes), qubits Fin n (from 0); reason: Lean convention; the same objects and instances
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Theorem A.4, p. 25

import Mathlib
import Definitions.hex_0e.hex_03.Def_DCPSim_PhasePoly

namespace DCPSim

/-- arXiv:2610.06811v1, Theorem A.4, p. 25 (discrete derivatives of Clifford phase polynomials).
If `d : 𝔽₂ⁿ → ℤ₈` is a Clifford phase polynomial, then for every `v ∈ 𝔽₂ⁿ` there are `r_v ∈ ℤ₄`
and a linear `ℓ_v : 𝔽₂ⁿ → 𝔽₂` with `Δ_v d(x) = 2r_v + 4ℓ_v(x) (mod 8)` (A.9). -/
theorem theorem_A_4 {n : ℕ} (d : Bits n → ZMod 8) (hd : IsCliffordPP d) (v : Bits n) :
    ∃ (r : ZMod 4) (ℓ : Bits n → ZMod 2), IsLinearF2 ℓ ∧
      ∀ x, dderiv v d x = 2 * (r.val : ZMod 8) + 4 * bitCast (ℓ x) := by sorry

end DCPSim
