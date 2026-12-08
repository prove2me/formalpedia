-- Prove2me | Theorems.hex_be.hex_5a.Thm_TakeokaWildeNoise_eq_35
-- name    : TakeokaWildeNoise.eq_35
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:26.597065+00:00
-- url     : https://prove2.me/theorems/be5a3fc9-ebc4-5b1a-b643-a2fc942c420d
-- title:
--   Eq. (35) — high-squeezing limit of the fidelity for thermal channels (corrected: single-copy probe state)
-- statement:
--   Let $\eta\in[0,1)$, $N_1,N_2\ge0$, and $\sigma_{N_i}=(\mathrm{id}_R\otimes\mathcal L_{\eta,N_i})(|\psi_{\rm TMS}(N_S)\rangle\langle\psi_{\rm TMS}(N_S)|)$ (one copy). As $N_S\to\infty$,
--   $$F(\sigma_{N_1},\sigma_{N_2})=\Big(\sqrt{(N_1+1)(N_2+1)}-\sqrt{N_1N_2}\Big)^{-2}+O(1/N_S)\qquad(34)$$
--   $$\phantom{F(\sigma_{N_1},\sigma_{N_2})}=F(\theta(N_1),\theta(N_2))+O(1/N_S),\qquad(35)$$
--   and $\lim_{N_S\to\infty}F(\sigma_{N_1},\sigma_{N_2})=F(\theta(N_1),\theta(N_2))$, where $F(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1^2$.
--
--   Differences from the source:
--   - correction: σ_{N^i_B} ≡ [(id_R ⊗ L_{η,N^i_B})(|ψ_TMS(N_S)⟩⟨ψ_TMS(N_S)|)]^{⊗M} (26) in (27)-(37) → the single-copy state σ_{N^i_B} = (id_R ⊗ L_{η,N^i_B})(|ψ_TMS(N_S)⟩⟨ψ_TMS(N_S)|) (M = 1); reason: notation repair: with the M-fold power the left sides of (27)-(37) would be M·D, M·V, F^M and M·I_F, while the right sides are single-copy thermal-state quantities; (33) writes M·D(σ_{N^1_B}‖σ_{N^2_B}) with the same σ, and (37) is said to agree with the single-copy value [53, Eq. (63)]; counterexample to the literal reading: M = 2, η = 0 gives D(σ‖σ′) = 2D(θ(N¹)‖θ(N²)) ≠ D(θ(N¹)‖θ(N²)) for N¹ ≠ N² with N² > 0
--   - encoding: single bosonic modes with annihilation operators â, ê and the unitaries defined by the Heisenberg relations (3)-(4) and (6)-(7) → Fock space ℓ²(ℕ), two modes ℓ²(ℕ × ℕ), no photon-number cutoff; the beam splitter and two-mode squeezer as Fock matrices U|j,k⟩ = Â^jÊ^kU|0,0⟩/√(j!k!) with Â = Uâ†U†, Ê = Uê†U† obtained by inverting (3)-(4), (6)-(7), and U|0,0⟩ the vacuum (beam splitter) or ∑ₙ G^{−1/2}((G−1)/G)^{n/2}|n,n⟩ (squeezer); channels by (2) with a coordinate partial trace; reason: the unitary is determined by the Heisenberg relations up to a global phase, which does not change the channel; checked numerically against the covariance matrix (38)-(41)
--   - encoding: expansions for large N_S, O(1/N_S), lim_{N_S→∞} → Filter.atTop on N_S ∈ ℝ; O(1/N_S) as Asymptotics.IsBigO atTop (fun N_S => 1/N_S), constants depending on the fixed η (or G), N^1_B, N^2_B; limits as Tendsto with the limit value stated; reason: the paper's asymptotic statements for fixed parameters
--   - encoding: F(ρ, σ) ≡ ‖√ρ√σ‖₁² → fidelity ρ σ = (Tr √(√ρ σ √ρ))², the square roots and the trace from complete eigenbases; reason: ‖√ρ√σ‖₁ = Tr|√ρ√σ| = Tr √(√ρσ√ρ); the same value
-- source:
--   M. Takeoka, M. M. Wilde, Optimal estimation and discrimination of excess noise in thermal and amplifier channels, arXiv:1611.09165v1, Eq. (35), p. 5

import Mathlib
import Definitions.hex_f2.hex_f3.Def_TakeokaWildeNoise_Divergences
import Definitions.hex_36.hex_4d.Def_TakeokaWildeNoise_Bosonic

open scoped Topology
open Filter Asymptotics

namespace TakeokaWildeNoise

/-- Eqs. (34)-(35) (arXiv:1611.09165v1, p. 5): thermal channels with transmissivity `η ∈ [0, 1)` and
excess noises `N₁, N₂ ≥ 0`, single-copy two-mode-squeezed-vacuum probe
`σ_{Nᵢ} = (id_R ⊗ L_{η,Nᵢ})(|ψ_TMS(N_S)⟩⟨ψ_TMS(N_S)|)`. As `N_S → ∞`,
`F(σ_{N₁}, σ_{N₂}) = (√((N₁+1)(N₂+1)) − √(N₁N₂))⁻² + O(1/N_S) = F(θ(N₁), θ(N₂)) + O(1/N_S)`
and `F(σ_{N₁}, σ_{N₂}) → F(θ(N₁), θ(N₂))`, with `F(ρ, σ) = ‖√ρ√σ‖₁²`. -/
theorem eq_35 (η N₁ N₂ : ℝ) (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂) :
    (fun NS => fidelity (sigmaOut η N₁ NS) (sigmaOut η N₂ NS) -
        ((Real.sqrt ((N₁ + 1) * (N₂ + 1)) - Real.sqrt (N₁ * N₂)) ^ 2)⁻¹)
      =O[atTop] (fun NS => 1 / NS) ∧
    (fun NS => fidelity (sigmaOut η N₁ NS) (sigmaOut η N₂ NS) -
        fidelity (thermal N₁) (thermal N₂)) =O[atTop] (fun NS => 1 / NS) ∧
    Tendsto (fun NS => fidelity (sigmaOut η N₁ NS) (sigmaOut η N₂ NS)) atTop
      (𝓝 (fidelity (thermal N₁) (thermal N₂))) := by sorry

end TakeokaWildeNoise
