-- Prove2me | Theorems.hex_d3.hex_33.Thm_TakeokaWildeNoise_eq_28_31
-- name    : TakeokaWildeNoise.eq_28_31
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:26.488167+00:00
-- url     : https://prove2.me/theorems/d3338975-0e6e-5410-a47e-3a37ca41c074
-- title:
--   Eqs. (28) and (31) — high-squeezing limits of the relative entropy and its variance for thermal channels (corrected: single-copy probe state)
-- statement:
--   Let $\eta\in[0,1)$, $N_1,N_2\ge0$, and $\sigma_{N_i}=(\mathrm{id}_R\otimes\mathcal L_{\eta,N_i})(|\psi_{\rm TMS}(N_S)\rangle\langle\psi_{\rm TMS}(N_S)|)$ (one copy). As $N_S\to\infty$:
--
--   1. $D(\sigma_{N_1}\|\sigma_{N_2})\to D(\theta(N_1)\|\theta(N_2))$ in $[0,\infty]$. Both sides are $+\infty$ when $N_2=0<N_1$.
--   2. If $N_2>0$, then $D(\sigma_{N_1}\|\sigma_{N_2})$ is eventually finite and
--   $$D(\sigma_{N_1}\|\sigma_{N_2})=-g(N_1,N_1)+g(N_1,N_2)+O(1/N_S)=D(\theta(N_1)\|\theta(N_2))+O(1/N_S)\qquad(27)\text{-}(28).$$
--   3. If $N_2>0$, then $V(\sigma_{N_1}\|\sigma_{N_2})$ is eventually finite,
--   $$V(\sigma_{N_1}\|\sigma_{N_2})=N_1(N_1+1)\log^2\frac{1+1/N_1}{1+1/N_2}+O(1/N_S)=V(\theta(N_1)\|\theta(N_2))+O(1/N_S)\qquad(30)\text{-}(31),$$
--   and $V(\sigma_{N_1}\|\sigma_{N_2})\to V(\theta(N_1)\|\theta(N_2))$.
--
--   The $O$-constants may depend on $\eta,N_1,N_2$.
--
--   Differences from the source:
--   - correction: σ_{N^i_B} ≡ [(id_R ⊗ L_{η,N^i_B})(|ψ_TMS(N_S)⟩⟨ψ_TMS(N_S)|)]^{⊗M} (26) in (27)-(37) → the single-copy state σ_{N^i_B} = (id_R ⊗ L_{η,N^i_B})(|ψ_TMS(N_S)⟩⟨ψ_TMS(N_S)|) (M = 1); reason: notation repair: with the M-fold power the left sides of (27)-(37) would be M·D, M·V, F^M and M·I_F, while the right sides are single-copy thermal-state quantities; (33) writes M·D(σ_{N^1_B}‖σ_{N^2_B}) with the same σ, and (37) is said to agree with the single-copy value [53, Eq. (63)]; counterexample to the literal reading: M = 2, η = 0 gives D(σ‖σ′) = 2D(θ(N¹)‖θ(N²)) ≠ D(θ(N¹)‖θ(N²)) for N¹ ≠ N² with N² > 0
--   - encoding: single bosonic modes with annihilation operators â, ê and the unitaries defined by the Heisenberg relations (3)-(4) and (6)-(7) → Fock space ℓ²(ℕ), two modes ℓ²(ℕ × ℕ), no photon-number cutoff; the beam splitter and two-mode squeezer as Fock matrices U|j,k⟩ = Â^jÊ^kU|0,0⟩/√(j!k!) with Â = Uâ†U†, Ê = Uê†U† obtained by inverting (3)-(4), (6)-(7), and U|0,0⟩ the vacuum (beam splitter) or ∑ₙ G^{−1/2}((G−1)/G)^{n/2}|n,n⟩ (squeezer); channels by (2) with a coordinate partial trace; reason: the unitary is determined by the Heisenberg relations up to a global phase, which does not change the channel; checked numerically against the covariance matrix (38)-(41)
--   - encoding: expansions for large N_S, O(1/N_S), lim_{N_S→∞} → Filter.atTop on N_S ∈ ℝ; O(1/N_S) as Asymptotics.IsBigO atTop (fun N_S => 1/N_S), constants depending on the fixed η (or G), N^1_B, N^2_B; limits as Tendsto with the limit value stated; reason: the paper's asymptotic statements for fixed parameters
--   - encoding: V(ρ‖σ) = Tr{ρ[log ρ − log σ − D(ρ‖σ)]²} → relEntVar through complete eigenbases ρ = ∑λᵢ|bᵢ⟩⟨bᵢ|, σ = ∑μⱼ|cⱼ⟩⟨cⱼ| as the variance of log λᵢ − log μⱼ under Pᵢⱼ = λᵢ|⟨bᵢ,cⱼ⟩|², value +∞ on support failure or infinite second moment; reason: Tr ρ(log ρ − log σ)^k = ∑ᵢⱼ λᵢ|⟨bᵢ,cⱼ⟩|²(log λᵢ − log μⱼ)^k for k = 1, 2, so the value is the same
--   - encoding: log without base → natural logarithm; reason: every formula of the paper is base-consistent; V, the fidelity and the QFI conversions use natural log
--   - encoding: (28) for N^1_B, N^2_B ≥ 0 → the limit in [0, ∞] (ℝ≥0∞) for all N₁, N₂ ≥ 0; the O(1/N_S) clauses of (27)-(28) and all of (30)-(31) under N₂ > 0, with finiteness of D and V stated; reason: when N₂ = 0 < N₁ both sides of (28) are +∞ (θ(0) is the vacuum) and a difference or O(1/N_S) is undefined; when N₂ = 0 the logarithm in (30) is undefined; only undefined cases are excluded
--   - encoding: log²((1 + 1/N^1_B)/(1 + 1/N^2_B)) at N^1_B = 0 → the same expression with Lean's 1/0 = 0, multiplied by N₁(N₁+1) = 0; reason: the term is 0 either way (V = 0 for the vacuum)
-- source:
--   M. Takeoka, M. M. Wilde, Optimal estimation and discrimination of excess noise in thermal and amplifier channels, arXiv:1611.09165v1, Eqs. (28) and (31), p. 5

import Mathlib
import Definitions.hex_f2.hex_f3.Def_TakeokaWildeNoise_Divergences
import Definitions.hex_36.hex_4d.Def_TakeokaWildeNoise_Bosonic

open scoped ENNReal Topology
open Filter Asymptotics

namespace TakeokaWildeNoise

/-- Eqs. (27)-(28) and (30)-(31) (arXiv:1611.09165v1, p. 5): thermal channels with transmissivity
`η ∈ [0, 1)` and excess noises `N₁, N₂ ≥ 0`, probed by one share of the two-mode squeezed vacuum,
`σ_{Nᵢ} = (id_R ⊗ L_{η,Nᵢ})(|ψ_TMS(N_S)⟩⟨ψ_TMS(N_S)|)` (single copy). As `N_S → ∞`:

1. `D(σ_{N₁}‖σ_{N₂}) → D(θ(N₁)‖θ(N₂))` in `[0, ∞]` (both sides are `+∞` when `N₂ = 0 < N₁`);
2. if `N₂ > 0`: `D(σ_{N₁}‖σ_{N₂})` is eventually finite and
   `D(σ_{N₁}‖σ_{N₂}) = −g(N₁, N₁) + g(N₁, N₂) + O(1/N_S) = D(θ(N₁)‖θ(N₂)) + O(1/N_S)` ((27)-(28));
3. if `N₂ > 0`: `V(σ_{N₁}‖σ_{N₂})` is eventually finite,
   `V(σ_{N₁}‖σ_{N₂}) = N₁(N₁+1) log²((1 + 1/N₁)/(1 + 1/N₂)) + O(1/N_S) = V(θ(N₁)‖θ(N₂)) + O(1/N_S)`
   ((30)-(31)), and `V(σ_{N₁}‖σ_{N₂}) → V(θ(N₁)‖θ(N₂))`.

The `O(1/N_S)` constants may depend on `η, N₁, N₂`. -/
theorem eq_28_31 (η N₁ N₂ : ℝ) (hη₀ : 0 ≤ η) (hη₁ : η < 1) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂) :
    Tendsto (fun NS => relEnt (sigmaOut η N₁ NS) (sigmaOut η N₂ NS)) atTop
        (𝓝 (relEnt (thermal N₁) (thermal N₂))) ∧
    (0 < N₂ →
      (∀ᶠ NS in atTop, relEnt (sigmaOut η N₁ NS) (sigmaOut η N₂ NS) ≠ ⊤) ∧
      (fun NS => (relEnt (sigmaOut η N₁ NS) (sigmaOut η N₂ NS)).toReal -
          (-gfun N₁ N₁ + gfun N₁ N₂)) =O[atTop] (fun NS => 1 / NS) ∧
      (fun NS => (relEnt (sigmaOut η N₁ NS) (sigmaOut η N₂ NS)).toReal -
          (relEnt (thermal N₁) (thermal N₂)).toReal) =O[atTop] (fun NS => 1 / NS)) ∧
    (0 < N₂ →
      (∀ᶠ NS in atTop, relEntVar (sigmaOut η N₁ NS) (sigmaOut η N₂ NS) ≠ ⊤) ∧
      (fun NS => (relEntVar (sigmaOut η N₁ NS) (sigmaOut η N₂ NS)).toReal -
          N₁ * (N₁ + 1) * Real.log ((1 + 1 / N₁) / (1 + 1 / N₂)) ^ 2)
        =O[atTop] (fun NS => 1 / NS) ∧
      (fun NS => (relEntVar (sigmaOut η N₁ NS) (sigmaOut η N₂ NS)).toReal -
          (relEntVar (thermal N₁) (thermal N₂)).toReal) =O[atTop] (fun NS => 1 / NS) ∧
      Tendsto (fun NS => relEntVar (sigmaOut η N₁ NS) (sigmaOut η N₂ NS)) atTop
        (𝓝 (relEntVar (thermal N₁) (thermal N₂)))) := by sorry

end TakeokaWildeNoise
