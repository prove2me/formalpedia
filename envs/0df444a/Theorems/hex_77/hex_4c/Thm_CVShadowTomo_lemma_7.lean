-- Prove2me | Theorems.hex_77.hex_4c.Thm_CVShadowTomo_lemma_7
-- name    : CVShadowTomo.lemma_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:42:11.204655+00:00
-- url     : https://prove2.me/theorems/774c3cb3-97b8-5987-a772-6bbf87b34ce2
-- title:
--   Lemma 7 — $\|\mathcal L_{(I+N_m)^\alpha}\mathcal R_{(I+N_m)^\alpha}(\mathcal P_M-\tilde{\mathcal P}_M)\|_{2\to1}\le\delta_0(\eta,M,\alpha,m)$, with the incomplete-Gamma form (131)
-- statement:
--   For all $\alpha\ge0$, all numbers of modes $m\in\mathbb N$ and truncation numbers $M\in\mathbb N$, all $\eta\ge0$, $R>\eta$ and every smooth cutoff $\xi_{\eta,R}$ with (75):
--   $$\big\|\mathcal L_{(I+N_m)^\alpha}\mathcal R_{(I+N_m)^\alpha}(\mathcal P_M-\tilde{\mathcal P}_M)\big\|_{2\to1}\le\delta_0(\eta,M,\alpha,m)\quad(76),$$
--   i.e. $\|(I+N_m)^\alpha(\mathcal P_M(T)-\tilde{\mathcal P}_M(T))(I+N_m)^\alpha\|_1\le\delta_0(\eta,M,\alpha,m)\|T\|_2$ for every Hilbert–Schmidt $T$, with $\delta_0(\eta,M,\alpha,m)=(mM+1)^{2\alpha}(M+1)^m3^{mM}e^{-\frac m4\eta^2}\big(\sum_{p=0}^{2M}\frac{\eta^{2p}}{2^pp!}\big)^{m/2}$ (77); and (131)
--   $$\delta_0(\eta,M,\alpha,m)=(mM+1)^{2\alpha}(M+1)^m3^{mM}\Big(\frac{\Gamma(2M+1,\eta^2/2)}{(2M)!}\Big)^{m/2},$$
--   $\Gamma(N,x)=\int_x^\infty ds\,e^{-s}s^{N-1}$ (132).
--
--   Differences from the source:
--   - encoding: operators on ℋ_m = L²(ℝ^m), trace class 𝒯₁, trace norm ‖·‖₁, states 𝒟(ℋ_m) → Fock-basis coefficient arrays on ℓ²(ℕ^m) (`Op`), the published nuclear trace class, `traceSize` (valued in [0, ∞], = ∞ off the trace class) and `State` (Dependency50.P33); reason: the Fock basis {|n⟩} is an orthonormal basis of L²(ℝ^m) (p. 6); the same operators, norms and states
--   - encoding: D(x) = e^{−ix^⊺ΩR} (20), characteristic function χ_Z(x) = Tr[Z D(x)] (28), block ordering R = (X_1..X_m, P_1..P_m) → Fock coefficients ⟨n|D(x)|n′⟩ = Π_j displacementMatrix(α_j(x))(n_j, n′_j) with α_j(x) = (x_j + i x_{j+m})/√2 (published Dependency50.P39 single-mode ⟨k|exp(z a† − z̄ a)|l⟩); χ_Z(x) = Σ_n Σ_k ⟨n|Z|k⟩⟨k|D(x)|n⟩; reason: this is (22) of the paper; phase-space points are functions on `ι ⊕ ι` with `inl j` = x_j, `inr j` = x_{j+m}; no other convention is involved
--   - encoding: operators given by their characteristic function: U_S Z U_S^† (35), 𝒢_{X,Y}(Z) (46), U_T^†|0⟩⟨0|U_T → `ofChar χ`, the Weyl inversion (29) ⟨n|Z|n′⟩ = ∫ d^{2m}x/(2π)^m χ(x)⟨n|D(−x)|n′⟩; U_S Z U_S^† = ofChar(x ↦ χ_Z(S^{−1}x)); reason: (29) inverts (28) on trace-class operators, and U_S^† D(x) U_S = D(S^{−1}x) by (35); only conjugation by U_S enters, so the metaplectic phase of U_S is irrelevant
--   - generalization: α > 0 → α ≥ 0; reason: Proposition 8 (79) uses δ₀(η, M, α/2, m) at α = 0; the α = 0 case follows from α > 0 by letting α → 0 (‖X‖₁ ≤ ‖H^αXH^α‖₁ since ‖H^{−α}‖ ≤ 1, and δ₀ is continuous in α); for α > 0 the statement is the printed one
--   - encoding: ‖Φ‖_{2→1} ≤ δ₀ for Φ = ℒ_{(I+N)^α}ℛ_{(I+N)^α}(𝒫_M − 𝒫̃_M) → ‖Φ(T)‖₁ ≤ δ₀‖T‖₂ for every operator T, both sides in [0, ∞]; reason: the induced norm bound is equivalent to the bound on every Hilbert–Schmidt T; for ‖T‖₂ = ∞ the right side is ∞
--   - reading: 𝒫̃_M built from “the” smooth function ξ_{η,R} with (75) → every smooth ξ : ℝ² → [0, 1] with (75), for the given η ≥ 0 and some R > η; reason: the paper fixes an unspecified admissible ξ; the bound is claimed for any of them
-- source:
--   S. Becker, N. Datta, L. Lami and C. Rouzé, Classical shadow tomography for continuous variables quantum systems, arXiv:2211.07578v2, Lemma 7, p. 11

import Mathlib
import Definitions.hex_bb.hex_e7.Def_CVShadowTomo_Truncation

open MeasureTheory
open scoped ENNReal Matrix

namespace CVShadowTomo

open QAlgorithms.Papers.Independent.Dependency50.P33 (traceSize)

/-- Lemma 7 (arXiv:2211.07578v2, p. 11; restated with (131) and proved on pp. 26-27). For all
`α ≥ 0`, all numbers of modes `m` and truncation numbers `M`, all `η ≥ 0`, `R > η` and every
smooth cutoff `ξ_{η,R}` with (75): `‖ℒ_{(I+N_m)^α} ℛ_{(I+N_m)^α}(𝒫_M − 𝒫̃_M)‖_{2→1} ≤ δ₀(η, M, α, m)`
(76), i.e. `‖(I+N_m)^α (𝒫_M(T) − 𝒫̃_M(T)) (I+N_m)^α‖₁ ≤ δ₀(η, M, α, m) ‖T‖₂` for every
Hilbert–Schmidt `T`, with `δ₀` of (77); and (131)
`δ₀(η, M, α, m) = (mM+1)^{2α} (M+1)^m 3^{mM} (Γ(2M+1, η²/2)/(2M)!)^{m/2}`. -/
theorem lemma_7 (α : ℝ) (hα : 0 ≤ α) (m M : ℕ) (η R : ℝ) (hη : 0 ≤ η) (hηR : η < R)
    (ξ : ℝ × ℝ → ℝ) (hξ : IsCutoff η R ξ) :
    (∀ T : Op (Fin m),
        traceSize (sandwich α (truncP M T - truncPTilde ξ M T)) ≤
          ENNReal.ofReal (delta0 η M α m) * hsNorm T) ∧
      delta0 η M α m =
        ((m * M + 1 : ℕ) : ℝ) ^ (2 * α) * ((M + 1 : ℕ) : ℝ) ^ m * (3 : ℝ) ^ (m * M) *
          (upperGamma (2 * M + 1) (η ^ 2 / 2) / (Nat.factorial (2 * M) : ℝ)) ^ ((m : ℝ) / 2) := by sorry

end CVShadowTomo
