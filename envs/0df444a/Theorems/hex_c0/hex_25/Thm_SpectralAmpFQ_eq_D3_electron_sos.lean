-- Prove2me | Theorems.hex_c0.hex_25.Thm_SpectralAmpFQ_eq_D3_electron_sos
-- name    : SpectralAmpFQ.eq_D3_electron_sos
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:20.038127+00:00
-- url     : https://prove2.me/theorems/c025a9de-3e44-5531-a423-75b8f719a66a
-- title:
--   Eq. (D3): $V+\beta_VI=\sum_\nu V_\nu^\dagger V_\nu+\sum_{j,\nu}X_{j,\nu}^\dagger X_{j,\nu}$ with $\beta_V=\eta\sum_\nu C_\nu=O(\eta\Delta^{-1})$
-- statement:
--   For every number of electrons $\eta$, every odd $N^{1/3}$ and every $\Omega>0$, the electron-electron interaction $V$ of Eq. (6) satisfies
--   $$V+\beta_V\mathbb I=\sum_{\nu\in G_0}V_\nu^\dagger V_\nu+\sum_{j=1}^\eta\sum_{\nu\in G_0}X_{j,\nu}^\dagger X_{j,\nu},\qquad\beta_V=\eta\sum_{\nu\in G_0}C_\nu,$$
--   with $V_\nu=\sqrt{C_\nu}\sum_j\sum_{p\in G:\,p-\nu\in G}|p-\nu\rangle\langle p|_j$ (D4) and $X_{j,\nu}=\sqrt{C_\nu}\sum_{p\in G:\,p-\nu\notin G}|p-\nu\rangle\langle p|_j$ (D5). There is moreover a universal constant $c>0$ with $\beta_V\le c\,\eta\,\Delta^{-1}$, $\Delta^{-1}=N^{1/3}/\Omega^{1/3}$ (D6).
--
--   Differences from the source:
--   - encoding: X̃_{j,ν} = Σ_{p−ν∉G}|p−ν⟩⟨p|_j maps into momenta outside the register basis G → X̃_{j,ν} maps into the register space whose electron j carries a momentum in the box B = [−3(n−1)/2, 3(n−1)/2]³ ⊇ G − G₀ (other electrons compared as momenta); reason: only X̃†X̃ = Σ_{p∈G, p−ν∉G}|p⟩⟨p|_j enters, and it is the same for every codomain containing G − G₀ (the paper notes this on p. 6)
--   - encoding: η electron registers (first quantization), physical states antisymmetric → operators on the full tensor product (ℂ^G)^{⊗η} as complex matrices indexed by Fin η → G; positions R_ℓ ∈ ℝ³ as Fin 3 → ℝ; n stands for N^{1/3}; reason: the identity holds on the full register space and restricts to every invariant sector; the paper writes all operators on the full register space
--   - reading: β_V = O(η∆^{-1}) (O-notation) → an explicit universal constant c > 0, chosen before all parameters (η, odd N^{1/3}, Ω > 0); reason: the uniform reading of O(·) in the paper’s asymptotic statements; the constant must not depend on η, N or Ω
-- source:
--   arXiv:2607.15358v1, Eq. (D3) (electron-electron sum of squares, Appendix D.1), p. 33

import Mathlib
import Definitions.hex_06.hex_8a.Def_SpectralAmpFQ_SOS

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace SpectralAmpFQ

/-- Eq. (D3) (arXiv:2607.15358v1, Appendix D.1, p. 33). For every number of electrons `η`, every
odd `N^{1/3} = n` and every `Ω > 0`, with `V_ν = √C_ν Σ_j Σ_{p ∈ G : p-ν ∈ G} |p-ν⟩⟨p|_j` (D4) and
`X_{j,ν} = √C_ν Σ_{p ∈ G : p-ν ∉ G} |p-ν⟩⟨p|_j` (D5):
`V + β_V I = Σ_{ν ∈ G₀} V_ν† V_ν + Σ_j Σ_{ν ∈ G₀} X_{j,ν}† X_{j,ν}` with `β_V = η Σ_{ν ∈ G₀} C_ν`;
and `β_V = O(η Δ⁻¹)` (D6) with a universal constant. -/
theorem eq_D3_electron_sos :
    (∀ (η n : ℕ), Odd n → ∀ Ω : ℝ, 0 < Ω →
      interV η n Ω + (((η : ℝ) * ∑ ν ∈ gridG0 n, Cnu Ω ν : ℝ) : ℂ) •
          (1 : Matrix (Reg η n) (Reg η n) ℂ) =
        (∑ ν ∈ gridG0 n, (Vnu η n Ω ν)ᴴ * Vnu η n Ω ν)
          + ∑ j : Fin η, ∑ ν ∈ gridG0 n, (Xjnu η n Ω j ν)ᴴ * Xjnu η n Ω j ν) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ (η n : ℕ), Odd n → ∀ Ω : ℝ, 0 < Ω →
      (η : ℝ) * ∑ ν ∈ gridG0 n, Cnu Ω ν ≤ c * η * invSpacing n Ω := by sorry

end SpectralAmpFQ
