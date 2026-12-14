-- Prove2me | Theorems.hex_a7.hex_ee.Thm_SpectralAmpFQ_eq_26_sos_representation
-- name    : SpectralAmpFQ.eq_26_sos_representation
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:17.875651+00:00
-- url     : https://prove2.me/theorems/a7ee3fb0-fff7-50f5-bdc7-0054780292a3
-- title:
--   Eq. (26): sum-of-squares form of $H+\beta I$ with $\beta=\eta\lambda_{\mathrm{out}}+\beta_{\mathrm{nuc}}$, so $H\succeq-\beta I$
-- statement:
--   Let $\eta\ge0$ be the number of electrons, $N^{1/3}$ odd, $\Omega>0$, and let there be $L$ nuclei with real charges $\zeta_\ell$ at positions $R_\ell\in\mathbb R^3$. Let $H=T+V+U$ be the first-quantized plane-wave Hamiltonian of Eqs. (4)-(7) on the $\eta$-electron register space. Then
--   $$H+\beta\mathbb I=\sum_{j=1}^\eta\sum_{w\in\{x,y,z\}}T_{j,w}^\dagger T_{j,w}+\sum_{\nu\in G_0}C_\nu\tilde V_\nu^\dagger\tilde V_\nu+\sum_{j=1}^\eta\sum_{\nu\in G_0}C_\nu\tilde X_{j,\nu}^\dagger\tilde X_{j,\nu}$$
--   with $T_{j,w},\tilde V_\nu,\tilde X_{j,\nu},C_\nu$ of Eqs. (27)-(30) and $\beta=\eta\lambda_{\mathrm{out}}+\beta_{\mathrm{nuc}}$ of (31)-(33). Explicitly,
--   $$\beta=\eta\sum_{\nu\in G_0}\frac1{2\pi\Omega^{1/3}\|\nu\|^2}+\sum_{\nu\in G_0}\frac{1}{2\pi\Omega^{1/3}\|\nu\|^2}\Big|\sum_\ell\zeta_\ell e^{ik_\nu\cdot R_\ell}\Big|^2 .$$
--   Moreover $\beta\ge0$, and $\beta>0$ whenever $\eta\ge1$ and $N^{1/3}\ge3$. Finally $H+\beta\mathbb I\succeq0$, so $-\beta$ is a lower bound on every eigenvalue of $H$, in particular on the ground-state energy.
--
--   Differences from the source:
--   - generalization: nuclear charges ζ_ℓ (positive) → ζ_ℓ any real; reason: the identity only uses ζ_ℓ ∈ ℝ (Ṽ_ν†Ṽ_ν produces |Σζ_ℓe^{ik·R}|²); specializes to positive charges
--   - generalization: N^{1/3} = 2^{n_p} − 1 (the later choice (16)) → every odd N^{1/3}; reason: (26) is stated in Section II.C before the choice (16) and holds for every odd N^{1/3}; specializes to 2^{n_p} − 1
--   - reading: "the positive shift, β, provides a lower bound of −β on the energy of the ground state" → 0 ≤ β always, 0 < β when η ≥ 1 and N^{1/3} ≥ 3, and (H + βI).PosSemidef; reason: β = 0 at η = 0 with no nuclei or at N^{1/3} = 1 (G₀ = ∅), so "positive" is read on the nondegenerate range; positive semidefiniteness of H + βI is equivalent to every eigenvalue of H being ≥ −β
--   - encoding: X̃_{j,ν} = Σ_{p−ν∉G}|p−ν⟩⟨p|_j maps into momenta outside the register basis G → X̃_{j,ν} maps into the register space whose electron j carries a momentum in the box B = [−3(n−1)/2, 3(n−1)/2]³ ⊇ G − G₀ (other electrons compared as momenta); reason: only X̃†X̃ = Σ_{p∈G, p−ν∉G}|p⟩⟨p|_j enters, and it is the same for every codomain containing G − G₀ (the paper notes this on p. 6)
--   - encoding: η electron registers (first quantization), physical states antisymmetric → operators on the full tensor product (ℂ^G)^{⊗η} as complex matrices indexed by Fin η → G; positions R_ℓ ∈ ℝ³ as Fin 3 → ℝ; n stands for N^{1/3}; reason: the identity holds on the full register space and restricts to every invariant sector; the paper writes all operators on the full register space
-- source:
--   arXiv:2607.15358v1, Eq. (26) (sum-of-squares representation of H, Section II.C), p. 5

import Mathlib
import Definitions.hex_06.hex_8a.Def_SpectralAmpFQ_SOS

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace SpectralAmpFQ

/-- Eq. (26) (arXiv:2607.15358v1, Section II.C, p. 5-6). For every number of electrons `η`, every
odd `N^{1/3} = n`, every cell volume `Ω > 0` and all nuclei (real charges `ζ_ℓ`, positions
`R_ℓ ∈ ℝ³`), the first-quantized Hamiltonian `H = T + V + U` of Eqs. (4)-(7) satisfies
`H + βI = Σ_j Σ_w T_{j,w}† T_{j,w} + Σ_{ν ∈ G₀} C_ν Ṽ_ν† Ṽ_ν + Σ_j Σ_{ν ∈ G₀} C_ν X̃_{j,ν}† X̃_{j,ν}`
with `T_{j,w}, Ṽ_ν, X̃_{j,ν}, C_ν` of Eqs. (27)-(30) and `β = η λ_out + β_nuc` of (31)-(33), whose
value is `η Σ_ν 1/(2πΩ^{1/3}‖ν‖²) + Σ_ν |Σ_ℓ ζ_ℓ e^{i k_ν·R_ℓ}|²/(2πΩ^{1/3}‖ν‖²)`; moreover `β ≥ 0`,
`β > 0` once `η ≥ 1` and `N^{1/3} ≥ 3`, and `H + βI ⪰ 0`, i.e. `-β` lower-bounds the spectrum of
`H`. -/
theorem eq_26_sos_representation (η n : ℕ) (hn : Odd n) (Ω : ℝ) (hΩ : 0 < Ω) (L : ℕ)
    (ζ : Fin L → ℝ) (R : Fin L → Fin 3 → ℝ) :
    Ham η n Ω ζ R + ((shiftBeta η n Ω ζ R : ℝ) : ℂ) • (1 : Matrix (Reg η n) (Reg η n) ℂ) =
        (∑ j : Fin η, ∑ w : Fin 3, (Tjw η n Ω j w)ᴴ * Tjw η n Ω j w)
        + (∑ ν ∈ gridG0 n, ((Cnu Ω ν : ℝ) : ℂ) • ((Vtilde η n Ω ζ R ν)ᴴ * Vtilde η n Ω ζ R ν))
        + (∑ j : Fin η, ∑ ν ∈ gridG0 n,
            ((Cnu Ω ν : ℝ) : ℂ) • ((Xtilde η n j ν)ᴴ * Xtilde η n j ν)) ∧
    shiftBeta η n Ω ζ R =
      (η : ℝ) * (∑ ν ∈ gridG0 n, 1 / (2 * Real.pi * cbrtVol Ω * sqNorm ν))
        + ∑ ν ∈ gridG0 n, 1 / (2 * Real.pi * cbrtVol Ω * sqNorm ν) *
            ‖∑ ℓ, (ζ ℓ : ℂ) * Complex.exp (Complex.I * (kdot Ω ν (R ℓ) : ℂ))‖ ^ 2 ∧
    0 ≤ shiftBeta η n Ω ζ R ∧
    (1 ≤ η → 3 ≤ n → 0 < shiftBeta η n Ω ζ R) ∧
    (Ham η n Ω ζ R + ((shiftBeta η n Ω ζ R : ℝ) : ℂ) •
      (1 : Matrix (Reg η n) (Reg η n) ℂ)).PosSemidef := by sorry

end SpectralAmpFQ
