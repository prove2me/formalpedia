-- Prove2me | Theorems.hex_73.hex_91.Thm_DCPSim_corollary_A_1
-- name    : DCPSim.corollary_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:58:33.877482+00:00
-- url     : https://prove2.me/theorems/7391cdf4-5921-5674-b281-05c3852c4fe5
-- title:
--   Corollary A.1 — $k$th-order phase polynomials are closed under affine pullback
-- statement:
--   If $q:\mathbb F_2^n\to\mathbb Z_{2^k}$ ($k\ge1$) is a $k$th-order phase polynomial and $\phi(y)=Ay\oplus b$ is an affine map $\mathbb F_2^m\to\mathbb F_2^n$ ($A$ any $n\times m$ matrix over $\mathbb F_2$), then $q\circ\phi$ is a $k$th-order phase polynomial on $\mathbb F_2^m$.
--
--   Differences from the source:
--   - encoding: F_2^n, vectors of C^{2^n}, qubits 1, …, n → Bits n = Fin n → ZMod 2, vectors Bits n → ℂ (computational-basis amplitudes), qubits Fin n (from 0); reason: Lean convention; the same objects and instances
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Corollary A.1, p. 24

import Mathlib
import Definitions.hex_0e.hex_03.Def_DCPSim_PhasePoly

namespace DCPSim

/-- arXiv:2610.06811v1, Corollary A.1, p. 24 (affine pullback). If `q : 𝔽₂ⁿ → ℤ_{2^k}` is a
`k`th-order phase polynomial and `ϕ(y) = Ay ⊕ b` is an affine map `𝔽₂^m → 𝔽₂ⁿ`, then `q ∘ ϕ` is a
`k`th-order phase polynomial on `𝔽₂^m`. -/
theorem corollary_A_1 {n m : ℕ} (k : ℕ) (hk : 1 ≤ k) (q : Bits n → ZMod (2 ^ k))
    (hq : IsPhasePolyK k q) (A : Matrix (Fin n) (Fin m) (ZMod 2)) (b : Bits n) :
    IsPhasePolyK k (fun y : Bits m => q (A.mulVec y + b)) := by sorry

end DCPSim
