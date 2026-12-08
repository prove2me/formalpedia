-- Prove2me | Theorems.hex_c5.hex_50.Thm_TakeokaWildeNoise_eq_37
-- name    : TakeokaWildeNoise.eq_37
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:26.853594+00:00
-- url     : https://prove2.me/theorems/c550e4bf-6ea4-5078-8a57-f361e7d373a4
-- title:
--   Eq. (37) — high-squeezing limit of the quantum Fisher information for thermal channels (corrected: single-copy probe state)
-- statement:
--   Let $\eta\in[0,1)$ and $N_B>0$, and let $\sigma_{N_B}=(\mathrm{id}_R\otimes\mathcal L_{\eta,N_B})(|\psi_{\rm TMS}(N_S)\rangle\langle\psi_{\rm TMS}(N_S)|)$ (one copy). For every $N_S>0$ the quantum Fisher information $I_F(N_B;\{\sigma_{N_B}\}_{N_B})$ of (21) exists, and
--   $$\lim_{N_S\to\infty}I_F(N_B;\{\sigma_{N_B}\}_{N_B})=\frac1{N_B(N_B+1)}.$$
--
--   Differences from the source:
--   - correction: σ_{N^i_B} ≡ [(id_R ⊗ L_{η,N^i_B})(|ψ_TMS(N_S)⟩⟨ψ_TMS(N_S)|)]^{⊗M} (26) in (27)-(37) → the single-copy state σ_{N^i_B} = (id_R ⊗ L_{η,N^i_B})(|ψ_TMS(N_S)⟩⟨ψ_TMS(N_S)|) (M = 1); reason: notation repair: with the M-fold power the left sides of (27)-(37) would be M·D, M·V, F^M and M·I_F, while the right sides are single-copy thermal-state quantities; (33) writes M·D(σ_{N^1_B}‖σ_{N^2_B}) with the same σ, and (37) is said to agree with the single-copy value [53, Eq. (63)]; counterexample to the literal reading: M = 2, η = 0 gives D(σ‖σ′) = 2D(θ(N¹)‖θ(N²)) ≠ D(θ(N¹)‖θ(N²)) for N¹ ≠ N² with N² > 0
--   - encoding: single bosonic modes with annihilation operators â, ê and the unitaries defined by the Heisenberg relations (3)-(4) and (6)-(7) → Fock space ℓ²(ℕ), two modes ℓ²(ℕ × ℕ), no photon-number cutoff; the beam splitter and two-mode squeezer as Fock matrices U|j,k⟩ = Â^jÊ^kU|0,0⟩/√(j!k!) with Â = Uâ†U†, Ê = Uê†U† obtained by inverting (3)-(4), (6)-(7), and U|0,0⟩ the vacuum (beam splitter) or ∑ₙ G^{−1/2}((G−1)/G)^{n/2}|n,n⟩ (squeezer); channels by (2) with a coordinate partial trace; reason: the unitary is determined by the Heisenberg relations up to a global phase, which does not change the channel; checked numerically against the covariance matrix (38)-(41)
--   - encoding: I_F(x; {σ_x}) ≡ lim_{δ→0} 8[1 − √F(σ_x, σ_{x+δ})]/δ² (21) → HasQFI ρ x q: Tendsto (δ ↦ 8(1 − √F(ρ x, ρ (x+δ)))/δ²) (𝓝[≠] 0) (𝓝 q); existence and value stated together; reason: two-sided limit over δ ≠ 0, as written in (21); no junk limit value is used
--   - encoding: F(ρ, σ) ≡ ‖√ρ√σ‖₁² → fidelity ρ σ = (Tr √(√ρ σ √ρ))², the square roots and the trace from complete eigenbases; reason: ‖√ρ√σ‖₁ = Tr|√ρ√σ| = Tr √(√ρσ√ρ); the same value
--   - encoding: N_B ≥ 0 → N_B > 0; reason: at N_B = 0 the two-sided limit δ → 0 in (21) needs σ_{N_B+δ} with N_B + δ < 0, which is not a state, and the right side 1/(N_B(N_B+1)) is undefined; only this undefined case is excluded
--   - reading: lim_{N_S→∞} I_F(N_B; {σ_{N_B}}) (the QFI at finite N_S taken to exist) → ∃ qfi : ℝ → ℝ with HasQFI (x ↦ σ_x) N_B (qfi N_S) for every N_S > 0 and qfi → 1/(N_B(N_B+1)); reason: the limit presupposes that I_F is defined at each N_S; existence is stated, not assumed
-- source:
--   M. Takeoka, M. M. Wilde, Optimal estimation and discrimination of excess noise in thermal and amplifier channels, arXiv:1611.09165v1, Eq. (37), p. 6

import Mathlib
import Definitions.hex_f2.hex_f3.Def_TakeokaWildeNoise_Divergences
import Definitions.hex_36.hex_4d.Def_TakeokaWildeNoise_Bosonic

open scoped Topology
open Filter

namespace TakeokaWildeNoise

/-- Eq. (37) (arXiv:1611.09165v1, p. 6): thermal channels with transmissivity `η ∈ [0, 1)` and
excess noise `N_B > 0`, single-copy two-mode-squeezed-vacuum probe
`σ_{N_B} = (id_R ⊗ L_{η,N_B})(|ψ_TMS(N_S)⟩⟨ψ_TMS(N_S)|)`. For every squeezing `N_S > 0` the quantum
Fisher information `I_F(N_B; {σ_{N_B}}_{N_B})` of (21) exists, and
`lim_{N_S→∞} I_F(N_B; {σ_{N_B}}_{N_B}) = 1/(N_B(N_B + 1))`. -/
theorem eq_37 (η N : ℝ) (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hN : 0 < N) :
    ∃ qfi : ℝ → ℝ, (∀ NS : ℝ, 0 < NS → HasQFI (fun x => sigmaOut η x NS) N (qfi NS)) ∧
      Tendsto qfi atTop (𝓝 (1 / (N * (N + 1)))) := by sorry

end TakeokaWildeNoise
