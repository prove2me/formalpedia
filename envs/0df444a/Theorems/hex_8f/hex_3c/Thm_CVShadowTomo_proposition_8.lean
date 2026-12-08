-- Prove2me | Theorems.hex_8f.hex_3c.Thm_CVShadowTomo_proposition_8
-- name    : CVShadowTomo.proposition_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:42:11.607507+00:00
-- url     : https://prove2.me/theorems/8f3c5f06-2bba-59e2-af41-03ce77561037
-- title:
--   Proposition 8 — weighted trace-norm errors of $\mathcal P_M(\rho)$ and $\tilde{\mathcal P}_M(\rho)$: $2(M+2)^{-(n-\alpha)/2}E_m^{(n)}$ (+ $\delta_0(\eta,M,\alpha/2,m)$)
-- statement:
--   Let $N_m$ be the number operator on $\mathcal H_m$, $H_m=I+N_m$, and $\rho$ a state with $E_m^{(n)}=\operatorname{Tr}[\rho H_m^n]<\infty$ for some $n>0$. Then for every $0\le\alpha<n$ and every $M\in\mathbb N$
--   $$\|\rho-\mathcal P_M(\rho)\|_1^{(\alpha)}\le2(M+2)^{-\frac{n-\alpha}2}E_m^{(n)}\quad(78),$$
--   and for every $0<\eta<R$ and every smooth cutoff $\xi_{\eta,R}$ with (75)
--   $$\|\rho-\tilde{\mathcal P}_M(\rho)\|_1^{(\alpha)}\le2(M+2)^{-\frac{n-\alpha}2}E_m^{(n)}+\delta_0(\eta,M,\tfrac\alpha2,m)\quad(79),$$
--   where $\|X\|_1^{(\alpha)}=\|H_m^{\alpha/2}XH_m^{\alpha/2}\|_1$ and $\delta_0$ is (77).
--
--   Differences from the source:
--   - encoding: operators on ℋ_m = L²(ℝ^m), trace class 𝒯₁, trace norm ‖·‖₁, states 𝒟(ℋ_m) → Fock-basis coefficient arrays on ℓ²(ℕ^m) (`Op`), the published nuclear trace class, `traceSize` (valued in [0, ∞], = ∞ off the trace class) and `State` (Dependency50.P33); reason: the Fock basis {|n⟩} is an orthonormal basis of L²(ℝ^m) (p. 6); the same operators, norms and states
--   - encoding: D(x) = e^{−ix^⊺ΩR} (20), characteristic function χ_Z(x) = Tr[Z D(x)] (28), block ordering R = (X_1..X_m, P_1..P_m) → Fock coefficients ⟨n|D(x)|n′⟩ = Π_j displacementMatrix(α_j(x))(n_j, n′_j) with α_j(x) = (x_j + i x_{j+m})/√2 (published Dependency50.P39 single-mode ⟨k|exp(z a† − z̄ a)|l⟩); χ_Z(x) = Σ_n Σ_k ⟨n|Z|k⟩⟨k|D(x)|n⟩; reason: this is (22) of the paper; phase-space points are functions on `ι ⊕ ι` with `inl j` = x_j, `inr j` = x_{j+m}; no other convention is involved
--   - encoding: operators given by their characteristic function: U_S Z U_S^† (35), 𝒢_{X,Y}(Z) (46), U_T^†|0⟩⟨0|U_T → `ofChar χ`, the Weyl inversion (29) ⟨n|Z|n′⟩ = ∫ d^{2m}x/(2π)^m χ(x)⟨n|D(−x)|n′⟩; U_S Z U_S^† = ofChar(x ↦ χ_Z(S^{−1}x)); reason: (29) inverts (28) on trace-class operators, and U_S^† D(x) U_S = D(S^{−1}x) by (35); only conjugation by U_S enters, so the metaplectic phase of U_S is irrelevant
--   - encoding: E_m^{(n)} = Tr[ρH_m^n] < ∞ (expected value (12)) → `moment ρ n < ⊤` in [0, ∞], and E_m^{(n)} its real value; reason: the same quantity and finiteness condition
--   - reading: 𝒫̃_M built from “the” smooth function ξ_{η,R} with (75) → every smooth ξ with (75) for every 0 < η < R; reason: the paper fixes an unspecified admissible ξ; the bound is claimed for any of them
-- source:
--   S. Becker, N. Datta, L. Lami and C. Rouzé, Classical shadow tomography for continuous variables quantum systems, arXiv:2211.07578v2, Proposition 8, p. 11

import Mathlib
import Definitions.hex_bb.hex_e7.Def_CVShadowTomo_Truncation

open MeasureTheory
open scoped ENNReal Matrix

namespace CVShadowTomo

open QAlgorithms.Papers.Independent.Dependency50.P33 (State)

/-- Proposition 8 (arXiv:2211.07578v2, p. 11). Let `H_m = I + N_m` and let `ρ` be an `m`-mode
state with `E_m^{(n)} = Tr[ρ H_m^n] < ∞` for some `n > 0`. Then for every `0 ≤ α < n` and every
truncation number `M`:
`‖ρ − 𝒫_M(ρ)‖₁^{(α)} ≤ 2(M+2)^{−(n−α)/2} E_m^{(n)}` (78), and, for every `0 < η < R` and every
smooth cutoff `ξ_{η,R}` with (75),
`‖ρ − 𝒫̃_M(ρ)‖₁^{(α)} ≤ 2(M+2)^{−(n−α)/2} E_m^{(n)} + δ₀(η, M, α/2, m)` (79). -/
theorem proposition_8 {m : ℕ} (ρ : State (Occ (Fin m))) (n : ℝ) (hn : 0 < n)
    (hE : moment ρ.coefficients n < ⊤) (α : ℝ) (hα0 : 0 ≤ α) (hαn : α < n) (M : ℕ) :
    wNorm α (ρ.coefficients - truncP M ρ.coefficients) ≤
        ENNReal.ofReal (2 * ((M : ℝ) + 2) ^ (-(n - α) / 2) * (moment ρ.coefficients n).toReal) ∧
      ∀ (η R : ℝ) (ξ : ℝ × ℝ → ℝ), 0 < η → η < R → IsCutoff η R ξ →
        wNorm α (ρ.coefficients - truncPTilde ξ M ρ.coefficients) ≤
          ENNReal.ofReal (2 * ((M : ℝ) + 2) ^ (-(n - α) / 2) * (moment ρ.coefficients n).toReal +
            delta0 η M (α / 2) m) := by sorry

end CVShadowTomo
