-- Prove2me | Theorems.hex_59.hex_3c.Thm_TakeokaWildeNoise_amplifier_limits
-- name    : TakeokaWildeNoise.amplifier_limits
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:55.68794+00:00
-- url     : https://prove2.me/theorems/593c13b1-2b73-55c0-b50f-774b8e4670f6
-- title:
--   Amplifier-channel limits (p. 6) — relative entropy, variance, fidelity and QFI converge to the thermal-state values (corrected: gain $G>1$, single-copy probe state)
-- statement:
--   Let $G>1$ and $\tau_N=(\mathrm{id}_R\otimes\mathcal A_{G,N})(|\psi_{\rm TMS}(N_S)\rangle\langle\psi_{\rm TMS}(N_S)|)$ (one copy). As $N_S\to\infty$:
--
--   1. $D(\tau_{N_1}\|\tau_{N_2})\to D(\theta(N_1)\|\theta(N_2))$ in $[0,\infty]$ for $N_1,N_2\ge0$;
--   2. $V(\tau_{N_1}\|\tau_{N_2})\to V(\theta(N_1)\|\theta(N_2))$ for $N_1\ge0$, $N_2>0$;
--   3. $F(\tau_{N_1},\tau_{N_2})\to F(\theta(N_1),\theta(N_2))$ for $N_1,N_2\ge0$;
--   4. for $N>0$, the quantum Fisher information $I_F(N;\{\tau_N\}_N)$ of (21) exists for every $N_S>0$ and tends to $1/(N(N+1))$.
--
--   These are the thermal-channel limits; they do not depend on the gain $G$.
--
--   Differences from the source:
--   - correction: gain G ≥ 1 (p. 3) → G > 1; reason: A_{1,N_B} is the identity channel for every N_B (G = 1 in (6) gives b = a), so τ_{N¹} = τ_{N²} and D(τ_{N¹}‖τ_{N²}) = 0 ≠ D(θ(N¹)‖θ(N²)) for N¹ ≠ N² (e.g. N¹ = 1, N² = 2); the thermal case excludes the analogous η = 1 for the same reason (p. 5); only G = 1 is excluded
--   - correction: σ_{N^i_B} ≡ [(id_R ⊗ L_{η,N^i_B})(|ψ_TMS(N_S)⟩⟨ψ_TMS(N_S)|)]^{⊗M} (26) in (27)-(37) → the single-copy state σ_{N^i_B} = (id_R ⊗ L_{η,N^i_B})(|ψ_TMS(N_S)⟩⟨ψ_TMS(N_S)|) (M = 1); reason: notation repair: with the M-fold power the left sides of (27)-(37) would be M·D, M·V, F^M and M·I_F, while the right sides are single-copy thermal-state quantities; (33) writes M·D(σ_{N^1_B}‖σ_{N^2_B}) with the same σ, and (37) is said to agree with the single-copy value [53, Eq. (63)]; counterexample to the literal reading: M = 2, η = 0 gives D(σ‖σ′) = 2D(θ(N¹)‖θ(N²)) ≠ D(θ(N¹)‖θ(N²)) for N¹ ≠ N² with N² > 0
--   - encoding: single bosonic modes with annihilation operators â, ê and the unitaries defined by the Heisenberg relations (3)-(4) and (6)-(7) → Fock space ℓ²(ℕ), two modes ℓ²(ℕ × ℕ), no photon-number cutoff; the beam splitter and two-mode squeezer as Fock matrices U|j,k⟩ = Â^jÊ^kU|0,0⟩/√(j!k!) with Â = Uâ†U†, Ê = Uê†U† obtained by inverting (3)-(4), (6)-(7), and U|0,0⟩ the vacuum (beam splitter) or ∑ₙ G^{−1/2}((G−1)/G)^{n/2}|n,n⟩ (squeezer); channels by (2) with a coordinate partial trace; reason: the unitary is determined by the Heisenberg relations up to a global phase, which does not change the channel; checked numerically against the covariance matrix (38)-(41)
--   - encoding: expansions for large N_S, O(1/N_S), lim_{N_S→∞} → Filter.atTop on N_S ∈ ℝ; O(1/N_S) as Asymptotics.IsBigO atTop (fun N_S => 1/N_S), constants depending on the fixed η (or G), N^1_B, N^2_B; limits as Tendsto with the limit value stated; reason: the paper's asymptotic statements for fixed parameters
--   - encoding: V(ρ‖σ) = Tr{ρ[log ρ − log σ − D(ρ‖σ)]²} → relEntVar through complete eigenbases ρ = ∑λᵢ|bᵢ⟩⟨bᵢ|, σ = ∑μⱼ|cⱼ⟩⟨cⱼ| as the variance of log λᵢ − log μⱼ under Pᵢⱼ = λᵢ|⟨bᵢ,cⱼ⟩|², value +∞ on support failure or infinite second moment; reason: Tr ρ(log ρ − log σ)^k = ∑ᵢⱼ λᵢ|⟨bᵢ,cⱼ⟩|²(log λᵢ − log μⱼ)^k for k = 1, 2, so the value is the same
--   - encoding: F(ρ, σ) ≡ ‖√ρ√σ‖₁² → fidelity ρ σ = (Tr √(√ρ σ √ρ))², the square roots and the trace from complete eigenbases; reason: ‖√ρ√σ‖₁ = Tr|√ρ√σ| = Tr √(√ρσ√ρ); the same value
--   - encoding: I_F(x; {σ_x}) ≡ lim_{δ→0} 8[1 − √F(σ_x, σ_{x+δ})]/δ² (21) → HasQFI ρ x q: Tendsto (δ ↦ 8(1 − √F(ρ x, ρ (x+δ)))/δ²) (𝓝[≠] 0) (𝓝 q); existence and value stated together; reason: two-sided limit over δ ≠ 0, as written in (21); no junk limit value is used
--   - encoding: the variance limit and the QFI for every N^i_B ≥ 0 → V for N₂ > 0, the QFI for N > 0; reason: V(θ(N₁)‖θ(0)) is undefined for N₁ > 0 (infinite relative entropy) and the QFI at N = 0 needs states with negative mean photon number; only undefined cases are excluded
--   - reading: quantities evaluated for the state [...]^{⊗M} converge to the same expressions given above → the four limits for the single-copy τ, with the QFI existing at every N_S > 0; reason: the 'expressions given above' are the single-copy thermal values of (28), (31), (35), (37); the paper gives no rate for the amplifier, so no O-clause is stated
-- source:
--   M. Takeoka, M. M. Wilde, Optimal estimation and discrimination of excess noise in thermal and amplifier channels, arXiv:1611.09165v1, Amplifier-channel limits (p. 6), p. 6

import Mathlib
import Definitions.hex_f2.hex_f3.Def_TakeokaWildeNoise_Divergences
import Definitions.hex_36.hex_4d.Def_TakeokaWildeNoise_Bosonic

open scoped ENNReal Topology
open Filter

namespace TakeokaWildeNoise

/-- Amplifier-channel limits (arXiv:1611.09165v1, p. 6): amplifier channels `A_{G,N}` with a fixed
gain `G > 1`, probed by one share of the two-mode squeezed vacuum,
`τ_{N} = (id_R ⊗ A_{G,N})(|ψ_TMS(N_S)⟩⟨ψ_TMS(N_S)|)` (single copy). As `N_S → ∞`, the relative
entropy, the relative entropy variance, the fidelity and the quantum Fisher information converge
to the thermal-state values, independently of `G`:

1. `D(τ_{N₁}‖τ_{N₂}) → D(θ(N₁)‖θ(N₂))` in `[0, ∞]` for `N₁, N₂ ≥ 0`;
2. `V(τ_{N₁}‖τ_{N₂}) → V(θ(N₁)‖θ(N₂))` for `N₁ ≥ 0`, `N₂ > 0`;
3. `F(τ_{N₁}, τ_{N₂}) → F(θ(N₁), θ(N₂))` for `N₁, N₂ ≥ 0`;
4. for `N > 0`, the quantum Fisher information `I_F(N; {τ_N}_N)` of (21) exists for every
   `N_S > 0` and tends to `1/(N(N + 1))`. -/
theorem amplifier_limits (G : ℝ) (hG : 1 < G) :
    (∀ N₁ N₂ : ℝ, 0 ≤ N₁ → 0 ≤ N₂ →
      Tendsto (fun NS => relEnt (tauOut G N₁ NS) (tauOut G N₂ NS)) atTop
        (𝓝 (relEnt (thermal N₁) (thermal N₂)))) ∧
    (∀ N₁ N₂ : ℝ, 0 ≤ N₁ → 0 < N₂ →
      Tendsto (fun NS => relEntVar (tauOut G N₁ NS) (tauOut G N₂ NS)) atTop
        (𝓝 (relEntVar (thermal N₁) (thermal N₂)))) ∧
    (∀ N₁ N₂ : ℝ, 0 ≤ N₁ → 0 ≤ N₂ →
      Tendsto (fun NS => fidelity (tauOut G N₁ NS) (tauOut G N₂ NS)) atTop
        (𝓝 (fidelity (thermal N₁) (thermal N₂)))) ∧
    (∀ N : ℝ, 0 < N →
      ∃ qfi : ℝ → ℝ, (∀ NS : ℝ, 0 < NS → HasQFI (fun x => tauOut G x NS) N (qfi NS)) ∧
        Tendsto qfi atTop (𝓝 (1 / (N * (N + 1))))) := by sorry

end TakeokaWildeNoise
