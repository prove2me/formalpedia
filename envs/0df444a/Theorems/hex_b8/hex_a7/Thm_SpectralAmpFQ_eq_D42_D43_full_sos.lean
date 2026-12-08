-- Prove2me | Theorems.hex_b8.hex_a7.Thm_SpectralAmpFQ_eq_D42_D43_full_sos
-- name    : SpectralAmpFQ.eq_D42_D43_full_sos
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:25.071506+00:00
-- url     : https://prove2.me/theorems/b8a7feff-17b7-5c79-b4ea-2d84b3bc593a
-- title:
--   Eqs. (D42)-(D43): full-Hamiltonian SOS via the $T+U$ factorization, $\beta=\Theta(\eta^4\Delta^{-3})$ (corrected: sign of $A$ and phase $e^{+ik_\nu\cdot R_\ell}$ in (D42))
-- statement:
--   (i) For every $\eta$, every odd $N^{1/3}$, $\Omega>0$, and $L\ge1$ nuclei with positive charges $\zeta_\ell$ at $R_\ell$ ($Z_{\mathrm{tot}}=\sum_\ell\zeta_\ell$), the Hamiltonian $H$ of Eq. (4) satisfies
--   $$H+\beta\mathbb I=\sum_{j,\ell,w,\nu}A_{j,\ell,\nu,w}^\dagger A_{j,\ell,\nu,w}+\sum_{j,\ell,\nu}Y_{j,\ell,\nu}^\dagger Y_{j,\ell,\nu}+\sum_{\nu\in G_0}V_\nu^\dagger V_\nu+\sum_{j,\nu}X_{j,\nu}^\dagger X_{j,\nu},$$
--   $$\beta=|G_0|\eta\frac{32\pi^2Z_{\mathrm{tot}}^2}{\Omega^2}\sum_{\nu\in G_0}\frac1{\|k_\nu\|^6}+\frac{\eta}{2\pi\Omega^{1/3}}\sum_{\nu\in G_0}\frac1{\|\nu\|^2}\qquad(D43).$$
--   Here $A_{j,\ell,\nu,w}$ and $Y_{j,\ell,\nu}$ are the sign-corrected single-electron operators of (D34)-(D36) acting on electron $j$, with weights $w_\ell=\zeta_\ell/Z_{\mathrm{tot}}$ and the phase $e^{+ik_\nu\cdot R_\ell}$ of Eq. (7). $V_\nu$ and $X_{j,\nu}$ are those of (D4)-(D5).
--
--   (ii) Fix the density $\rho=\eta/\Omega$, impose charge neutrality $Z_{\mathrm{tot}}=\eta$, and bound the grid spacing by $\Delta\le\Delta_0$. Then $\beta=\Theta(\eta^4\Delta^{-3})$: there are $c_1,c_2>0$, depending only on $\rho$ and $\Delta_0$, with $c_1\eta^4\Delta^{-3}\le\beta\le c_2\eta^4\Delta^{-3}$ for all $\eta\ge1$ and odd $N^{1/3}\ge3$.
--
--   Differences from the source:
--   - correction: A_{j,ℓ,ν,w} built from (D34) with the minus sign → A_{j,ℓ,ν,w} built from the plus-sign A_{ℓ,ν,w}; reason: same cause as Eqs. (D29)-(D30) and (D37)-(D38): with the printed sign the single-electron terms reproduce T − U; excluded cases: none
--   - correction: A_{j,ℓ,ν,w}, Y_{j,ℓ,ν} repeat (D33)-(D36), whose phase is e^{−ik_ν·R_ℓ}, while H of Eq. (4) uses U of (7) with e^{+ik_ν·R_ℓ} → A_{j,ℓ,ν,w} uses the phase e^{+ik_ν·R_ℓ} (A_{ℓ,ν,w} built for nuclei at −R_ℓ); β is unchanged since it does not depend on R; reason: with the printed phase the right side reproduces U with R_ℓ ↦ −R_ℓ, not U of (7); counterexample to the printed statement: η = 2, N^{1/3} = 3, Ω = 2.7, ζ = (1, 2), R₁ = (0.1, 0.3, −0.2), R₂ = (0.5, −0.4, 0.7), max-entry residual 0.91 with the printed phase, 3·10^{-12} with both repairs; excluded cases: none
--   - reading: β = Θ(η⁴∆^{-3}) → fixed density Ω = η/ρ, charge neutrality Z_tot = η, ∆ ≤ ∆₀, N^{1/3} ≥ 3, η ≥ 1; ∃ c₁, c₂ > 0 depending only on ρ and ∆₀; reason: η⁴ needs Z_tot = η and Ω ∝ η (the fixed-density convention stated for (D30)); the ηλ_out term is O(η⁴∆^{-3}) only for bounded ∆; N^{1/3} = 1 gives β = 0
--   - reading: "with multiple nuclei" (charges, weights ζ_ℓ/Z_tot positive) → L ≥ 1 and ζ_ℓ > 0; reason: the weights ζ_ℓ/Z_tot must be positive and sum to 1; with L = 0 the A-terms vanish and T is not reproduced
--   - encoding: X̃_{j,ν} = Σ_{p−ν∉G}|p−ν⟩⟨p|_j maps into momenta outside the register basis G → X̃_{j,ν} maps into the register space whose electron j carries a momentum in the box B = [−3(n−1)/2, 3(n−1)/2]³ ⊇ G − G₀ (other electrons compared as momenta); reason: only X̃†X̃ = Σ_{p∈G, p−ν∉G}|p⟩⟨p|_j enters, and it is the same for every codomain containing G − G₀ (the paper notes this on p. 6)
--   - encoding: η electron registers (first quantization), physical states antisymmetric → operators on the full tensor product (ℂ^G)^{⊗η} as complex matrices indexed by Fin η → G; positions R_ℓ ∈ ℝ³ as Fin 3 → ℝ; n stands for N^{1/3}; reason: the identity holds on the full register space and restricts to every invariant sector; the paper writes all operators on the full register space
-- source:
--   arXiv:2607.15358v1, Eqs. (D42)-(D43) (full Hamiltonian SOS via the T + U factorization), p. 36

import Mathlib
import Definitions.hex_6a.hex_6e.Def_SpectralAmpFQ_AppendixD

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace SpectralAmpFQ

/-- Eqs. (D42)-(D43) (arXiv:2607.15358v1, Appendix D.2, p. 36), sign- and phase-corrected.
(i) For every `η`, odd `N^{1/3}`, `Ω > 0`, `L ≥ 1` nuclei with positive charges `ζ_ℓ` at `R_ℓ`:
`H + βI = Σ_{j,ℓ,w,ν} A_{j,ℓ,ν,w}† A_{j,ℓ,ν,w} + Σ_{j,ℓ,ν} Y_{j,ℓ,ν}† Y_{j,ℓ,ν}
  + Σ_ν V_ν† V_ν + Σ_{j,ν} X_{j,ν}† X_{j,ν}`, with `H` of Eq. (4), the sign-corrected
`A_{j,ℓ,ν,w}` with weights `ζ_ℓ/Z_tot` and the phase `e^{+i k_ν·R_ℓ}` of Eq. (7), and
`β = |G₀| η (32π² Z_tot²/Ω²) Σ_ν ‖k_ν‖⁻⁶ + (η/(2πΩ^{1/3})) Σ_ν ‖ν‖⁻²` (D43).
(ii) At fixed density `ρ = η/Ω` with charge neutrality `Z_tot = η` and grid spacing `Δ ≤ Δ₀`,
`β = Θ(η⁴ Δ⁻³)` for `N^{1/3} ≥ 3`, the constants depending only on `ρ` and `Δ₀`. -/
theorem eq_D42_D43_full_sos :
    (∀ (η n : ℕ), Odd n → ∀ Ω : ℝ, 0 < Ω → ∀ (L : ℕ), 1 ≤ L → ∀ (ζ : Fin L → ℝ),
      (∀ ℓ, 0 < ζ ℓ) → ∀ R : Fin L → Fin 3 → ℝ,
      Ham η n Ω ζ R + ((betaFull η n Ω (∑ ℓ, ζ ℓ) : ℝ) : ℂ) • (1 : Matrix (Reg η n) (Reg η n) ℂ) =
        (∑ j : Fin η, ∑ ℓ, ∑ w : Fin 3, ∑ ν ∈ gridG0 n,
            (Ajlvw η n Ω ζ R j ℓ ν w)ᴴ * Ajlvw η n Ω ζ R j ℓ ν w)
          + (∑ j : Fin η, ∑ ℓ, ∑ ν ∈ gridG0 n, (Yjlnu η n Ω ζ j ℓ ν)ᴴ * Yjlnu η n Ω ζ j ℓ ν)
          + (∑ ν ∈ gridG0 n, (Vnu η n Ω ν)ᴴ * Vnu η n Ω ν)
          + ∑ j : Fin η, ∑ ν ∈ gridG0 n, (Xjnu η n Ω j ν)ᴴ * Xjnu η n Ω j ν) ∧
    ∀ ρ Δ₀ : ℝ, 0 < ρ → 0 < Δ₀ → ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (η n : ℕ), 1 ≤ η → Odd n → 3 ≤ n → spacing n ((η : ℝ) / ρ) ≤ Δ₀ →
        c₁ * (η : ℝ) ^ 4 * invSpacing n ((η : ℝ) / ρ) ^ 3 ≤ betaFull η n ((η : ℝ) / ρ) η ∧
          betaFull η n ((η : ℝ) / ρ) η ≤ c₂ * (η : ℝ) ^ 4 * invSpacing n ((η : ℝ) / ρ) ^ 3 := by sorry

end SpectralAmpFQ
