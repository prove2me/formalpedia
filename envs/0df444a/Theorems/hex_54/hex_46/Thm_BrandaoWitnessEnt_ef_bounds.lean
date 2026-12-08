-- Prove2me | Theorems.hex_54.hex_46.Thm_BrandaoWitnessEnt_ef_bounds
-- name    : BrandaoWitnessEnt.ef_bounds
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:54:13.412528+00:00
-- url     : https://prove2.me/theorems/54461040-dad9-5873-8367-ee4263e220a0
-- title:
--   Entanglement of formation bounds (p. 13) (corrected: $R_r/D$ in (a); (80) false for $d\ge3$)
-- statement:
--   Let $d\ge2$ and $\rho$ a density operator on $\mathbb C^d\otimes\mathbb C^d$, with $D=d^2$, the natural logarithm and $H$ the binary entropy.
--   * (a) $E_F(\rho)\ge H\big((1+\sqrt{1-4(R_r(\rho)/D)^2})/2\big)$, with $R_r$ the random robustness of Eq. (17) (noise $I/D$).
--   * (b) The printed bound (80), $E_F(\rho)\ge\frac{\log d-1}{d}R_G(\rho)$, holds for every $d\le2$ (there its right side is $\le0$) and is false for every $d\ge3$: there is a density operator $\rho$ on $\mathbb C^d\otimes\mathbb C^d$ with $E_F(\rho)<\frac{\log d-1}{d}R_G(\rho)$.
--
--   Differences from the source:
--   - correction: E_F(ρ) ≥ H((1 + √(1 − 4R_r²(ρ)))/2) → E_F(ρ) ≥ H((1 + √(1 − 4(R_r(ρ)/D)²))/2), D = d²; reason: with the paper's own definition (17) (noise I/D) a pure state has R_r(ψ) = D·c₁c₂, not the quoted c₁c₂ of (77) (the singlet has R_r = 2, SDP at planning for 2 × 2 and 2 × 3). So 4R_r² can exceed 1 and the printed bound is ill-posed. With R_r/D = c₁c₂ the proof (Eq. (78), convexity of R_r, f increasing and convex on [0, 1/2]) goes through. No case is excluded
--   - correction: E_F(ρ) ≥ ((log d − 1)/d) R_G(ρ) (80) → holds for d ≤ 2; for every d ≥ 3 a density operator violates it; reason: for the pure state with Schmidt coefficients (√(1 − ε²), ε, 0, …), E_F = E_E = O(ε² log(1/ε)) while R_G = (Σ c_i)² − 1 ≈ 2ε, so the right side exceeds the left for small ε; this inherits the failure of Eq. (79). No source-backed repair exists
--   - reading: log (base not stated) → natural logarithm (Real.binEntropy, Real.log, E_E with negMulLog); reason: the paper does not fix the base; the failure of (80) for d ≥ 3 holds in either base
--   - reading: R_r in (a) and R_G in (b) on ℂ^d ⊗ ℂ^d → the bipartite (full separability) R_r of Eq. (17) and R_G of Eq. (13); reason: Sec. XII concerns bipartite states
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, Entanglement of formation bounds (p. 13), p. 13

import Mathlib
import Definitions.hex_34.hex_a5.Def_BrandaoWitnessEnt_Multipartite
import Definitions.hex_82.hex_85.Def_BrandaoWitnessEnt_Bipartite
import Definitions.hex_7f.hex_56.Def_BrandaoWitnessEnt_Formation

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-- **Entanglement of formation bounds** (p. 13), corrected. For `d ≥ 2` and density operators `ρ`
on `ℂ^d ⊗ ℂ^d` (natural logarithm): (a) `E_F(ρ) ≥ H((1 + √(1 − 4(R_r(ρ)/D)²))/2)` with
`D = d²` (the paper writes `R_r`, normalized as in its quoted `R_r(ψ) = c₁c₂`; with the paper's
Eq. (17), `R_r(ψ) = D c₁c₂`); (b) the printed bound (80) `E_F(ρ) ≥ ((log d − 1)/d) R_G(ρ)` holds
for every `d ≤ 2` and is false for every `d ≥ 3`: there is a density operator violating it. -/
theorem ef_bounds :
    (∀ d : ℕ, 2 ≤ d → ∀ ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ, IsDensity ρ →
      Real.binEntropy ((1 + Real.sqrt (1 - 4 * (bipRr ρ / (d : ℝ) ^ 2) ^ 2)) / 2) ≤ EF ρ) ∧
    (∀ d : ℕ, d ≤ 2 → ∀ ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ, IsDensity ρ →
      (Real.log d - 1) / d * bipRG ρ ≤ EF ρ) ∧
    (∀ d : ℕ, 3 ≤ d → ∃ ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ, IsDensity ρ ∧
      EF ρ < (Real.log d - 1) / d * bipRG ρ) := by sorry

end BrandaoWitnessEnt
