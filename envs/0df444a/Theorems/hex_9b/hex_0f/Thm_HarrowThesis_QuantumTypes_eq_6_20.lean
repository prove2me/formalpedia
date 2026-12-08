-- Prove2me | Theorems.hex_9b.hex_0f.Thm_HarrowThesis_QuantumTypes_eq_6_20
-- name    : HarrowThesis.QuantumTypes.eq_6_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:15:12.346368+00:00
-- url     : https://prove2.me/theorems/9b0fd187-eab1-530a-8de5-f9f838f374a7
-- title:
--   Eq. (6.20): $\exp(-nD(\bar\lambda\|r))(n+d)^{-d(d+1)/2}\le\operatorname{Tr}\Pi_\lambda\rho^{\otimes n}\Pi_\lambda\le\exp(-nD(\bar\lambda\|r))(n+d)^{d(d-1)/2}$
-- statement:
--   Let $\rho$ be a $d\times d$ density matrix with eigenvalues $r_1\ge\cdots\ge r_d$ ($r=\operatorname{spec}\rho$), $n\ge1$ and $\lambda\in\mathcal I_{d,n}$. Let $\Pi_\lambda$ be the projector onto $\mathcal Q^d_\lambda\otimes\mathcal P_\lambda\subset(\mathbb C^d)^{\otimes n}$ (Eq. (6.18)) and $q^d_\lambda(\rho)$ the action of $\rho^{\otimes n}$ on the Schur module $\mathcal Q^d_\lambda$. Then $\operatorname{Tr}\Pi_\lambda\rho^{\otimes n}\Pi_\lambda=\operatorname{Tr}q^d_\lambda(\rho)\cdot\dim\mathcal P_\lambda$ and
--   $$\exp(-nD(\bar\lambda\|r))(n+d)^{-d(d+1)/2}\le\operatorname{Tr}\Pi_\lambda\rho^{\otimes n}\Pi_\lambda\le\exp(-nD(\bar\lambda\|r))(n+d)^{d(d-1)/2},$$
--   where $\bar\lambda=\lambda/n$, $D$ is the relative entropy in bits and $\exp$ is base 2. Zero eigenvalues are allowed: if $r_i=0<\lambda_i$ for some $i$ then $D(\bar\lambda\|r)=+\infty$ and both bounds are $0$.
--
--   Differences from the source:
--   - encoding: n ≥ 1 implicit (t̄ = t/n, λ̄ = λ/n) → hypothesis 0 < n; reason: the normalized type/diagram is undefined at n = 0; excludes only that undefined case
--   - encoding: ρ a d × d density matrix with eigenvalues r₁ ≥ ⋯ ≥ r_d (r = spec ρ) → IsSpectrumOf ρ r: r sorted probability vector and ρ = U diag(r) U* with U unitary; reason: the spectral theorem; every density matrix has exactly one such r
--   - encoding: Tr Π_λ ρ^{⊗n} Π_λ in the two inequalities (a real number) → real part of the complex matrix trace; reason: the trace is real (Π_λ and ρ^{⊗n} Hermitian), so the real part is the trace
--   - encoding: exp(−nD) with D = +∞ when some letter of positive weight has probability 0 → expNegMul n D = 0 when D = ⊤ (EReal-valued D, real or ⊤); reason: Lean convention for exp(−∞) = 0; same value on every instance
--   - encoding: q^d_λ(ρ) for singular ρ defined by continuity from GL_d (p. 125) → published polynomialRepresentation λ ρ: ρ^{⊗n} restricted to the Schur module, for every matrix ρ; reason: the restriction is polynomial in the entries of ρ, hence continuous, so it is the continuous extension; same value on every ρ
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Eq. (6.20), p. 129

import Mathlib
import Definitions.hex_85.hex_71.Def_HarrowThesis_QuantumTypes_Basic

noncomputable section

open scoped Matrix

namespace HarrowThesis.QuantumTypes

open QAlgorithms.Schur KWSpectrum.Estimator

/-- Harrow, arXiv:quant-ph/0512255v1, Eq. (6.20), p. 129 (§6.2): let `ρ` be a `d × d` density
matrix with eigenvalues `r₁ ≥ ⋯ ≥ r_d` (`r = spec ρ`), `n ≥ 1` and `λ ∈ I_{d,n}`. Then
`Tr Π_λ ρ^{⊗n} Π_λ = Tr q^d_λ(ρ) · dim P_λ` (`q^d_λ(ρ)` the action of `ρ^{⊗n}` on the Schur module
`Q^d_λ`, `P_λ` the Specht module), and
`exp(−nD(λ̄‖r)) (n + d)^{−d(d+1)/2} ≤ Tr Π_λ ρ^{⊗n} Π_λ ≤ exp(−nD(λ̄‖r)) (n + d)^{d(d−1)/2}`,
with `λ̄ = λ/n`, `exp` base 2, `D` the relative entropy in bits and `exp(−n · ∞) = 0`. -/
theorem eq_6_20 {d n : ℕ} (hn : 0 < n) (lam : Partition d n)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (r : Fin d → ℝ) (hr : IsSpectrumOf ρ r) :
    (isotypicProjector lam * QAlgorithms.piKron n ρ * isotypicProjector lam).trace =
        LinearMap.trace ℂ (schurModule lam) (polynomialRepresentation lam ρ) * (dimP lam : ℂ) ∧
      expNegMul n (relEntropy (youngFrac lam) r) / (n + d : ℝ) ^ (d * (d + 1) / 2) ≤
        frameWeight ρ lam ∧
      frameWeight ρ lam ≤
        expNegMul n (relEntropy (youngFrac lam) r) * (n + d : ℝ) ^ (d * (d - 1) / 2) := by sorry

end HarrowThesis.QuantumTypes
