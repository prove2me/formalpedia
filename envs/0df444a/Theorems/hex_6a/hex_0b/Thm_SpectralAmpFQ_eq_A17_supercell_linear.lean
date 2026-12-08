-- Prove2me | Theorems.hex_6a.hex_0b.Thm_SpectralAmpFQ_eq_A17_supercell_linear
-- name    : SpectralAmpFQ.eq_A17_supercell_linear
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:42.583625+00:00
-- url     : https://prove2.me/theorems/6a0b3efa-4863-5bdb-a017-a0d2439a0b86
-- title:
--   Eq. (A17): $\beta'_{\mathrm{nuc}}=N_c\beta_{\mathrm{nuc}}$ for cubic supercells
-- statement:
--   Fix a cubic primitive cell of volume $\Omega>0$ with grid $N^{1/3}=n$ odd and nuclei $\zeta_\ell$ at $R_\ell$. Take its cubic supercell of $N_c=m^3$ copies ($m\ge1$): volume $m^3\Omega$, with nuclei $\zeta_\ell$ at $R_\ell+\Omega^{1/3}t$ for $t\in\{0,\dots,m-1\}^3$. Put it on an odd grid $N'^{1/3}=n'$ that keeps the primitive momentum cutoff, $\lfloor(n'-1)/m\rfloor=n-1$. Then
--   $$\beta'_{\mathrm{nuc}}=m^3\,\beta_{\mathrm{nuc}}=N_c\,\beta_{\mathrm{nuc}},$$
--   with $\beta_{\mathrm{nuc}}$ of Eq. (33) computed on each cell and grid.
--
--   Differences from the source:
--   - reading: "a supercell of N_c copies of the primitive cell" → a cubic supercell of N_c = m³ copies (m per axis), volume m³Ω, nuclei ζ_ℓ at R_ℓ + Ω^{1/3}t, t ∈ {0,…,m−1}³; reason: the paper assumes cubic cells (Section II.A), so a cubic supercell has m³ copies
--   - reading: supercell grid not specified; (A15) sums over the primitive reciprocal vectors k_ν, ν ∈ G₀ → supercell grid N'^{1/3} = n' odd with ⌊(n' − 1)/m⌋ = n − 1 (Lean: (n' − 1)/m = n − 1 in ℕ); reason: (A15) needs the supercell cutoff to keep exactly the primitive momenta mν, ν ∈ G₀ (same ∆ as in (A18)); this includes n' = m·n for odd m; excluded: supercell grids with another momentum cutoff, for which (A17) fails in general
--   - generalization: nuclear charges ζ_ℓ > 0 → ζ_ℓ any real; reason: the phase cancellation (A15)-(A16) does not use the sign; specializes to positive charges
-- source:
--   arXiv:2607.15358v1, Eq. (A17) (βnuc is exactly linear for supercells, Appendix A), p. 20

import Mathlib
import Definitions.hex_98.hex_14.Def_SpectralAmpFQ_Supercell

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace SpectralAmpFQ

/-- Eq. (A17) (arXiv:2607.15358v1, Appendix A, p. 20). Take a cubic primitive cell (volume
`Ω > 0`, grid `N^{1/3} = n` odd, nuclei `ζ_ℓ` at `R_ℓ`) and its cubic supercell of `N_c = m³`
copies (volume `m³Ω`, nuclei `ζ_ℓ` at `R_ℓ + Ω^{1/3} t`, `t ∈ {0,…,m-1}³`) on a grid
`N'^{1/3} = n'` (odd) that keeps the primitive momentum cutoff, `⌊(n' - 1)/m⌋ = n - 1`. Then
`β'_nuc = N_c β_nuc`. -/
theorem eq_A17_supercell_linear (Ω : ℝ) (hΩ : 0 < Ω) (n : ℕ) (hn : Odd n) (L : ℕ)
    (ζ : Fin L → ℝ) (R : Fin L → Fin 3 → ℝ) (m n' : ℕ) (hm : 1 ≤ m) (hn' : Odd n')
    (hgrid : (n' - 1) / m = n - 1) :
    betaNuc n' (superVol m Ω) (superCharge (m := m) ζ) (superPos (m := m) Ω R) =
      (m : ℝ) ^ 3 * betaNuc n Ω ζ R := by sorry

end SpectralAmpFQ
