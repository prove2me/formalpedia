-- Prove2me | Theorems.hex_6f.hex_18.Thm_SpectralAmpFQ_eq_D39_D40_optimal_weights
-- name    : SpectralAmpFQ.eq_D39_D40_optimal_weights
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:49.715047+00:00
-- url     : https://prove2.me/theorems/6f18152a-f8ff-5700-a878-97f208a3331e
-- title:
--   Eqs. (D39)-(D40): the optimal weights $w_\ell=\zeta_\ell/Z_{\mathrm{tot}}$ minimize $\beta^{(1)}$, with minimum $|G_0|\frac{32\pi^2Z_{\mathrm{tot}}^2}{\Omega^2}\sum_\nu\|k_\nu\|^{-6}$
-- statement:
--   Let there be $L\ge1$ nuclei with positive charges $\zeta_\ell>0$, and $Z_{\mathrm{tot}}=\sum_\ell\zeta_\ell$.
--   - For all positive weights with $\sum_\ell w_\ell=1$, $\sum_\ell\zeta_\ell^2/w_\ell\ge Z_{\mathrm{tot}}^2$, and equality holds only for $w_\ell=\zeta_\ell/Z_{\mathrm{tot}}$ (D39).
--   - The weights $\zeta_\ell/Z_{\mathrm{tot}}$ are positive, sum to $1$, and attain $Z_{\mathrm{tot}}^2$.
--   - Hence the minimal shift, for every odd $N^{1/3}$ and $\Omega>0$, is
--   $$\beta^{(1)}\big|_{w_\ell=\zeta_\ell/Z_{\mathrm{tot}}}=|G_0|\frac{32\pi^2Z_{\mathrm{tot}}^2}{\Omega^2}\sum_{\nu\in G_0}\frac1{\|k_\nu\|^6}\qquad(D40).$$
--
--   Differences from the source:
--   - reading: "Optimizing the weights w_ℓ so that the constant shift is minimal gives w_ℓ = ζ_ℓ/Z_tot (D39), β^{(1)} = … (D40)" → over positive weights summing to 1, Σ ζ_ℓ²/w_ℓ ≥ Z_tot² with equality only at w = ζ/Z_tot, these weights are admissible and attain Z_tot², and β^{(1)} at them equals (D40); reason: "optimizing gives" = unique minimizer plus minimum value; β^{(1)} is a positive multiple of Σ ζ_ℓ²/w_ℓ when G₀ ≠ ∅
--   - encoding: L nuclei with positive weights summing to 1 (L ≥ 1 implicit) → hypothesis 1 ≤ L; reason: weights with Σ_ℓ w_ℓ = 1 exist only for L ≥ 1, and at L = 0 the optimal weights ζ_ℓ/Z_tot are 0/0; the hypothesis excludes only this undefined case
-- source:
--   arXiv:2607.15358v1, Eqs. (D39)-(D40) (optimal weights for the T + U shift), p. 36

import Mathlib
import Definitions.hex_6a.hex_6e.Def_SpectralAmpFQ_AppendixD

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace SpectralAmpFQ

/-- Eqs. (D39)-(D40) (arXiv:2607.15358v1, Appendix D.2, p. 36). For `L ≥ 1` nuclei with positive charges `ζ_ℓ`
(`Z_tot = Σ_ℓ ζ_ℓ`), over positive weights with `Σ_ℓ w_ℓ = 1` the quantity `Σ_ℓ ζ_ℓ²/w_ℓ` (hence
`β^{(1)}`) is at least `Z_tot²`, with equality only at `w_ℓ = ζ_ℓ/Z_tot` (D39); these weights are
admissible and attain `Z_tot²`, so the minimal shift is
`β^{(1)} = |G₀| (32π² Z_tot²/Ω²) Σ_{ν ∈ G₀} ‖k_ν‖⁻⁶` (D40). -/
theorem eq_D39_D40_optimal_weights (L : ℕ) (hL : 1 ≤ L) (ζ : Fin L → ℝ) (hζ : ∀ ℓ, 0 < ζ ℓ) :
    (∀ wt : Fin L → ℝ, (∀ ℓ, 0 < wt ℓ) → ∑ ℓ, wt ℓ = 1 →
      (∑ ℓ, ζ ℓ) ^ 2 ≤ ∑ ℓ, ζ ℓ ^ 2 / wt ℓ ∧
      (∑ ℓ, ζ ℓ ^ 2 / wt ℓ = (∑ ℓ, ζ ℓ) ^ 2 → wt = fun ℓ => ζ ℓ / ∑ m, ζ m)) ∧
    (∀ ℓ, 0 < ζ ℓ / ∑ m, ζ m) ∧ (∑ ℓ, ζ ℓ / ∑ m, ζ m) = 1 ∧
    ∑ ℓ, ζ ℓ ^ 2 / (ζ ℓ / ∑ m, ζ m) = (∑ ℓ, ζ ℓ) ^ 2 ∧
    ∀ n : ℕ, Odd n → ∀ Ω : ℝ, 0 < Ω →
      beta1 n Ω ζ (fun ℓ => ζ ℓ / ∑ m, ζ m) =
        ((gridG0 n).card : ℝ) * (32 * Real.pi ^ 2 * (∑ ℓ, ζ ℓ) ^ 2 / Ω ^ 2) *
          ∑ ν ∈ gridG0 n, 1 / kSq Ω ν ^ 3 := by sorry

end SpectralAmpFQ
