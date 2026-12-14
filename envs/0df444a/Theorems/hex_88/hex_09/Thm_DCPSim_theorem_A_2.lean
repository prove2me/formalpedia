-- Prove2me | Theorems.hex_88.hex_09.Thm_DCPSim_theorem_A_2
-- name    : DCPSim.theorem_A_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:59:01.251941+00:00
-- url     : https://prove2.me/theorems/88098a85-b903-5230-9397-c553a69d204c
-- title:
--   Theorem A.2 — discrete derivatives of $k$th-order phase polynomials
-- statement:
--   Let $q:\mathbb F_2^n\to\mathbb Z_{2^k}$ be a $k$th-order phase polynomial with $k\ge2$. For every $v$ there are a constant $r_v\in\mathbb Z_{2^k}$ and a $(k-1)$st-order phase polynomial $q_v:\mathbb F_2^n\to\mathbb Z_{2^{k-1}}$ with $\Delta_vq(x)=r_v+2q_v(x)\pmod{2^k}$ (A.5). More generally, for $1\le s<k$ every $s$-fold discrete derivative $\Delta_{v_1}\cdots\Delta_{v_s}q$ is a constant plus $2^s$ times a $(k-s)$th-order phase polynomial, and every $k$-fold derivative is constant.
--
--   Differences from the source:
--   - encoding: F_2^n, vectors of C^{2^n}, qubits 1, …, n → Bits n = Fin n → ZMod 2, vectors Bits n → ℂ (computational-basis amplitudes), qubits Fin n (from 0); reason: Lean convention; the same objects and instances
--   - encoding: 2q_v(x), 2^s p(x) with q_v, p valued in Z_{2^{k−1}}, Z_{2^{k−s}} → 2·(q_v x).val, 2^s·(p x).val computed in Z_{2^k}; reason: multiplication by 2^s from Z_{2^{k−s}} to Z_{2^k} is well defined on representatives
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Theorem A.2, p. 24

import Mathlib
import Definitions.hex_0e.hex_03.Def_DCPSim_PhasePoly

namespace DCPSim

/-- arXiv:2610.06811v1, Theorem A.2, p. 24 (discrete derivatives of phase polynomials). Let
`q : 𝔽₂ⁿ → ℤ_{2^k}` be a `k`th-order phase polynomial, `k ≥ 2`. For every `v` there are a constant
`r_v ∈ ℤ_{2^k}` and a `(k−1)`st-order phase polynomial `q_v : 𝔽₂ⁿ → ℤ_{2^{k−1}}` with
`Δ_v q = r_v + 2 q_v (mod 2^k)` (A.5). More generally, for `1 ≤ s < k` every `s`-fold discrete
derivative is a constant plus `2^s` times a `(k−s)`th-order phase polynomial, and every `k`-fold
derivative is constant. (`2^s p` with `p` valued in `ℤ_{2^{k−s}}` is computed through the
representative `p.val`; it is well defined modulo `2^k`.) -/
theorem theorem_A_2 {n : ℕ} (k : ℕ) (hk : 2 ≤ k) (q : Bits n → ZMod (2 ^ k))
    (hq : IsPhasePolyK k q) :
    (∀ v : Bits n, ∃ (r : ZMod (2 ^ k)) (qv : Bits n → ZMod (2 ^ (k - 1))),
      IsPhasePolyK (k - 1) qv ∧ ∀ x, dderiv v q x = r + 2 * ((qv x).val : ZMod (2 ^ k))) ∧
    (∀ s : ℕ, 1 ≤ s → s < k → ∀ vs : List (Bits n), vs.length = s →
      ∃ (r : ZMod (2 ^ k)) (p : Bits n → ZMod (2 ^ (k - s))),
        IsPhasePolyK (k - s) p ∧ ∀ x, iterDeriv vs q x = r + 2 ^ s * ((p x).val : ZMod (2 ^ k))) ∧
    (∀ vs : List (Bits n), vs.length = k → ∃ r : ZMod (2 ^ k), ∀ x, iterDeriv vs q x = r) := by sorry

end DCPSim
