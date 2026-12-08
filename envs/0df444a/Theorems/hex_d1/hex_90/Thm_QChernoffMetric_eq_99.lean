-- Prove2me | Theorems.hex_d1.hex_90.Thm_QChernoffMetric_eq_99
-- name    : QChernoffMetric.eq_99
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:00.696772+00:00
-- url     : https://prove2.me/theorems/d190e1a6-f1b0-585f-8a2c-8677519c6ea7
-- title:
--   Eq. (99) — equal temperature, no relative displacement: $s^*=1/2$ and $Q=1/\cosh R=[\cosh^2(r_0-r_1)+\sin^2(\phi_0-\phi_1)\sinh2r_0\sinh2r_1]^{-1/2}$
-- statement:
--   For $\rho_i=\rho(\beta,\xi,r_i,\phi_i)$ (same temperature $\beta>0$, no relative displacement) the minimization over $s$ gives $s^*=1/2$ and
--   $$Q=\frac1{\cosh R}=[\cosh^2(r_0-r_1)+\sin^2(\phi_0-\phi_1)\sinh2r_0\sinh2r_1]^{-1/2},$$
--   $\cosh2R=\cos^2(\phi_0-\phi_1)\cosh[2(r_0-r_1)]+\sin^2(\phi_0-\phi_1)\cosh[2(r_0+r_1)]$ (Eq. (98)), independent of $\beta$.
--
--   Differences from the source:
--   - encoding: D(u) = exp[i(u₂q̂ − u₁p̂)], S(r, φ) exponentials of unbounded operators on the Fock space; ρ^s, tr for trace-class operators → Fock space ℓ²(ℕ); D, S unitaries characterized by their Heisenberg relations a D = D(a + (u₁ + iu₂)/√2), a S = S(a cosh r − e^{−2iφ}a† sinh r) in Fock matrix elements (unique up to a phase, which cancels in ρ); ρ^s by the continuous functional calculus; tr A = Σ_n ⟨n|A|n⟩; reason: these relations are the defining Heisenberg actions of the paper's unitaries; existence is asserted in clause (o) of eq_91; same states
--   - encoding: squeezing operator S(r, φ) of p. 14 → the unitary with S†aS = a cosh r − e^{−2iφ}a† sinh r (the φ-sign fixed by Eq. (87); see eq_91); reason: (99) depends on φ₀ − φ₁ only through cos² and sin², so it is the same for either sign of φ
--   - encoding: Q = min_s Q_s, s* = 1/2 → IsMinOn on (0,1) at 1/2 and QchernOp (infimum over [0,1]) equal to the stated values; R any real with cosh 2R as in (98); reason: footnote 3; cosh 2R ≥ 1, so such R exists and cosh R is determined
-- source:
--   J. Calsamiglia, R. Muñoz-Tapia, Ll. Masanes, A. Acín, E. Bagan, The quantum Chernoff bound as a measure of distinguishability between density matrices: application to qubit and Gaussian states, arXiv:0708.2343v2, Eq. (99), p. 15

import Mathlib
import Definitions.hex_6a.hex_c8.Def_QChernoffMetric_Gaussian

open Matrix Filter Topology

namespace QChernoffMetric

/-- **Eq. (99)** — Gaussian states with the same temperature and no relative displacement
(arXiv:0708.2343v2, p. 15). For `β > 0` and `ρᵢ = ρ(β, ξ, rᵢ, φᵢ)`: `Q_s` attains its minimum over
`(0,1)` at `s* = 1/2`, and
`Q = 1/cosh R = [cosh²(r₀ − r₁) + sin²(φ₀ − φ₁) sinh 2r₀ sinh 2r₁]^{−1/2}`, where
`cosh 2R = cos²(φ₀ − φ₁) cosh[2(r₀ − r₁)] + sin²(φ₀ − φ₁) cosh[2(r₀ + r₁)]` (Eq. (98)); the value does not
depend on `β`. -/
theorem eq_99 (β : ℝ) (hβ : 0 < β) (ξ : Fin 2 → ℝ) (r₀ r₁ φ₀ φ₁ : ℝ) :
    IsMinOn (QsOp (gaussState β ξ r₀ φ₀) (gaussState β ξ r₁ φ₁)) (Set.Ioo 0 1) (1 / 2) ∧
    QchernOp (gaussState β ξ r₀ φ₀) (gaussState β ξ r₁ φ₁) =
      (Real.cosh (r₀ - r₁) ^ 2 +
        Real.sin (φ₀ - φ₁) ^ 2 * Real.sinh (2 * r₀) * Real.sinh (2 * r₁)) ^ (-(1 / 2 : ℝ)) ∧
    (∀ R : ℝ, Real.cosh (2 * R) = Real.cos (φ₀ - φ₁) ^ 2 * Real.cosh (2 * (r₀ - r₁)) +
        Real.sin (φ₀ - φ₁) ^ 2 * Real.cosh (2 * (r₀ + r₁)) →
      QchernOp (gaussState β ξ r₀ φ₀) (gaussState β ξ r₁ φ₁) = 1 / Real.cosh R) := by sorry

end QChernoffMetric
