-- Prove2me | Theorems.hex_6f.hex_cf.Thm_SpecBeyondKW_lemma_6_8
-- name    : SpecBeyondKW.lemma_6_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:32:05.085633+00:00
-- url     : https://prove2.me/theorems/6fcf39aa-1bdf-5f40-aed2-e997faadb552
-- title:
--   Lemma 6.8 — D_B(ρ,σ)² ≤ D_χ²(ρ‖σ) for PSD operators
-- statement:
--   Let $\rho,\sigma\in\mathbb C^{d\times d}$ be PSD. Then $D_B(\rho,\sigma)^2\le D_{\chi^2}(\rho\|\sigma)$.
--
--   Differences from the source:
--   - encoding: D_χ² ∈ [0, ∞] → comparison in ℝ≥0∞ (ENNReal.ofReal (D_B²) ≤ chiSq ρ σ); reason: D_χ² = ∞ when supp ρ ⊄ supp σ
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Lemma 6.8, p. 50 (PDF 50)

import Mathlib
import Definitions.hex_7f.hex_f9.Def_SpecBeyondKW_Bures

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- **Lemma 6.8** (Bures distance and Bures χ²-divergence), arXiv:2607.27117v1, p. 50. For PSD `ρ, σ ∈ ℂ^{d×d}`,
`D_B(ρ, σ)² ≤ D_χ²(ρ‖σ)` (in `[0, ∞]`; `D_χ² = ∞` unless `supp ρ ⊆ supp σ`). -/
theorem lemma_6_8 (d : ℕ) (ρ σ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) :
    ENNReal.ofReal (buresDist ρ σ ^ 2) ≤ chiSq ρ σ := by sorry

end SpecBeyondKW
