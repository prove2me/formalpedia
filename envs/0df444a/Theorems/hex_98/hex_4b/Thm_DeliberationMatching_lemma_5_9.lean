-- Prove2me | Theorems.hex_98.hex_4b.Thm_DeliberationMatching_lemma_5_9
-- name    : DeliberationMatching.lemma_5_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:34:55.823182+00:00
-- url     : https://prove2.me/theorems/984b13c5-4a08-58a3-8927-1a889a66a775
-- title:
--   Lemma 5.9 — the constraints $f(AC)\ge1-\lambda$, $f(CB)\ge\lambda$ can be made tight without increasing $\Phi_R$
-- statement:
--   In the mass model with tie handling, let $\lambda\in[1/2,1]$, $w\ge0$, $R>0$, and let the instance $I=(\rho,X,Y,\text{ties})$ satisfy $f(AC)\ge1-\lambda$ and $f(CB)\ge\lambda$, where $f(AC)$ is computed with an $A$-optimal and $f(CB)$ with a $C$-optimal mass matching. Then there is an instance $\hat I=(\rho,\hat X,\hat Y,\widehat{\text{ties}})$ with $\hat f(AC)=1-\lambda$ and $\hat f(CB)=\lambda$ (again with optimal matchings) and $\Phi_R(\hat X,\hat Y)\le\Phi_R(X,Y)$, each side with its own $Z_{\min}$.
--
--   Differences from the source:
--   - reading: Φ_R(X′, Y′) → Φ_R(X̂, Ŷ) of the instance Î; reason: X′, Y′ are not defined in the statement; they are Î's variables (notation slip)
--   - reading: an instance (ties resolved 'in any consistent way') → an instance carries fractional tie handling: a part τ of each tied voter's mass on the first side and a fraction θ of each tied pair's matched mass favouring the first candidate; reason: the proof (p. 19, PDF 21) moves subsets P′, S′ of tied pairs and voters of masses ε₁, ε₂; exact tightness needs this
--   - generalization: there exists an instance Î → Î has the same support and the same masses ρ; only X, Y and the tie handling change; reason: the proof's instances I_t shift X (then Y) on the same voters; such an Î is an instance, so the Lean conclusion implies the source's
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Lemma 5.9, p. 18 (PDF 20)

import Mathlib
import Definitions.hex_c6.hex_63.Def_DeliberationMatching_MassMatching

set_option autoImplicit false

namespace DeliberationMatching

/-- **Lemma 5.9** (arXiv:2511.00986v2, p. 18), in the mass model with tie handling. Let an instance
`I = (ρ, X, Y, ties)` satisfy `f(AC) ≥ 1 − λ` and `f(CB) ≥ λ`, where `f(AC)` is computed with an
`A`-optimal `(A, C)` mass matching and `f(CB)` with a `C`-optimal `(C, B)` one. Then there is an
instance `Î = (ρ, X̂, Ŷ, ties')` on the same voter masses with `f̂(AC) = 1 − λ`, `f̂(CB) = λ` (again
with optimal matchings) and `Φ_R(X̂, Ŷ) ≤ Φ_R(X, Y)` (each side with its own `Z_min`). -/
theorem lemma_5_9 {V : Type} [Fintype V] (ρ : V → ℝ) (hρ : IsMassDistribution ρ)
    (lam w R : ℝ) (hlam₁ : 1 / 2 ≤ lam) (hlam₂ : lam ≤ 1) (hw : 0 ≤ w) (hR : 0 < R)
    (X Y : V → ℝ) (tX tY : TieRule V) (htX : tX.Valid ρ) (htY : tY.Valid ρ)
    (hAC : ∃ μ, IsOptimalMassMatching ρ X tX μ ∧ 1 - lam ≤ massWeight w ρ X tX μ)
    (hCB : ∃ ν, IsOptimalMassMatching ρ Y tY ν ∧ lam ≤ massWeight w ρ Y tY ν) :
    ∃ (X' Y' : V → ℝ) (tX' tY' : TieRule V), tX'.Valid ρ ∧ tY'.Valid ρ ∧
      (∃ μ, IsOptimalMassMatching ρ X' tX' μ ∧ massWeight w ρ X' tX' μ = 1 - lam) ∧
      (∃ ν, IsOptimalMassMatching ρ Y' tY' ν ∧ massWeight w ρ Y' tY' ν = lam) ∧
      Phi R ρ X' Y' ≤ Phi R ρ X Y := by sorry

end DeliberationMatching
