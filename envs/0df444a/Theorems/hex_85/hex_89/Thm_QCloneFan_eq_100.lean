-- Prove2me | Theorems.hex_85.hex_89.Thm_QCloneFan_eq_100
-- name    : QCloneFan.eq_100
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:10:03.928464+00:00
-- url     : https://prove2.me/theorems/8589d462-8970-510b-abd2-e4f661a9fa7f
-- title:
--   Eqs. (96)-(100) — unified 1 → 3 cloner: reduction (98), normalization (99), fidelities (100), 7/9 (corrected: T† in (97); F₂, F₃ of (100))
-- statement:
--   For real `c = (α, β, γ, δ, μ, ν)`, `T = αI + βP₁₂ + γP₁₃ + δP₂₃ + μP₁₂₃ + νP₁₃₂` (96) and every qubit `ψ`, the output `ρ = (1/2) T(|ψ⟩⟨ψ| ⊗ I ⊗ I)T†` (97, with `T†` on the right) has (98) `ρ₁ = c₁|ψ⟩⟨ψ| + c₂ I`, `c₁ = 2(α²+δ²+αδ) + α(2β+2γ+μ+ν) + δ(2μ+2ν+β+γ) + μν + βγ`, `c₂ = β²+μ²+γ²+ν²+βμ+βν+γμ+γν`; (99) `Tr ρ = 1` iff `c₁ + 2c₂ = 1`; under (99) the fidelities `F₁ = 1 − ½[(β+μ)² + (β+ν)² + (γ+μ)² + (γ+ν)²]`, `F₂ = 1 − ½[(α+γ)² + (α+δ)² + (γ+ν)² + (δ+ν)²]`, `F₃ = 1 − ½[(α+β)² + (α+δ)² + (β+μ)² + (δ+μ)²]` (F₂, F₃ corrected from the printed (100)); and all parameters `1/6` give `F₁ = F₂ = F₃ = 7/9`.
--
--   Differences from the source:
--   - correction: (97) ρ = ½ T(|ψ⟩⟨ψ| ⊗ I ⊗ I) T → ρ = ½ T(|ψ⟩⟨ψ| ⊗ I ⊗ I) T†; reason: with T on both sides (98)-(99) fail whenever μ ≠ ν (numerical check); T† is what the construction (69) gives, and (98)-(99) hold for it
--   - correction: the expanded second and third lines of (97) → not stated term by term; ρ is its first line and (98)-(100) are stated; reason: read term by term (each ket-bra as written, "trans." the adjoint) the printed expansion is not ½T(…)T† (numerical check, MODERATION_NOTES.md); its operators are linearly dependent, so no unique corrected grouping exists; the conclusions drawn from it are stated
--   - correction: (100) F₂ = 1 − ½[(α+δ)² + (α+ν)² + (γ+δ)² + (γ+ν)²], F₃ = 1 − ½[(α+δ)² + (α+μ)² + (β+δ)² + (β+μ)²] → F₂ = 1 − ½[(α+γ)² + (α+δ)² + (γ+ν)² + (δ+ν)²], F₃ = 1 − ½[(α+β)² + (α+δ)² + (β+μ)² + (δ+μ)²]; reason: counterexample α = γ = 1/√6, other parameters 0 (normalized): the second qubit is I/2, F₂ = 1/2, printed 2/3 (companion eq_100_printed_false); the printed F₂, F₃ match another labelling of the permutations, not (96)
--   - encoding: P₁₂₃ moves qubit 1 to place 2, 2 to 3, 3 to 1 → MixedCloning.Optimal.permMatrix 3 (finRotate 3); reason: the published permutation operator moves the qubit at site s to site p(s)
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. III.D, Eqs. (96)-(100), p. 25

import Mathlib
import Definitions.hex_53.hex_61.Def_QCloneFan_Machines

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. III.D, Eqs. (96)-(100)** (arXiv:1301.2956v4, pp. 25-26; Wang et al.), corrected. For real
`c = (α, β, γ, δ, μ, ν)`, `T = αI + βP₁₂ + γP₁₃ + δP₂₃ + μP₁₂₃ + νP₁₃₂` (96) and every qubit `ψ`,
the output `ρ = (1/2) T(|ψ⟩⟨ψ| ⊗ I ⊗ I)T†` (97, with `T†` on the right) has
(98) `ρ₁ = c₁|ψ⟩⟨ψ| + c₂ I`, `c₁ = 2(α²+δ²+αδ) + α(2β+2γ+μ+ν) + δ(2μ+2ν+β+γ) + μν + βγ`,
`c₂ = β²+μ²+γ²+ν²+βμ+βν+γμ+γν`; (99) `Tr ρ = 1` iff `c₁ + 2c₂ = 1`; under (99) the fidelities
`F₁ = 1 − ½[(β+μ)² + (β+ν)² + (γ+μ)² + (γ+ν)²]`,
`F₂ = 1 − ½[(α+γ)² + (α+δ)² + (γ+ν)² + (δ+ν)²]`,
`F₃ = 1 − ½[(α+β)² + (α+δ)² + (β+μ)² + (δ+μ)²]` (F₂, F₃ corrected from the printed (100)); and
all parameters `1/6` give `F₁ = F₂ = F₃ = 7/9`. -/
theorem eq_100 (c : Fin 6 → ℝ) (ψ : Fin 2 → ℂ) (hψ : IsUnitVec ψ) :
    let T := unifiedT c
    let ρ := (1 / 2 : ℂ) • (T * siteOp 0 (ketbra ψ ψ) * Tᴴ)
    let α := c 0
    let β := c 1
    let γ := c 2
    let δ := c 3
    let μ := c 4
    let ν := c 5
    let c₁ : ℝ := 2 * (α ^ 2 + δ ^ 2 + α * δ) + α * (2 * β + 2 * γ + μ + ν) +
      δ * (2 * μ + 2 * ν + β + γ) + μ * ν + β * γ
    let c₂ : ℝ := β ^ 2 + μ ^ 2 + γ ^ 2 + ν ^ 2 + β * μ + β * ν + γ * μ + γ * ν
    siteReduce 0 ρ = (c₁ : ℂ) • ketbra ψ ψ + (c₂ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    (ρ.trace = 1 ↔ c₁ + 2 * c₂ = 1) ∧
    (c₁ + 2 * c₂ = 1 →
      expect (siteReduce 0 ρ) ψ =
        ((1 - ((β + μ) ^ 2 + (β + ν) ^ 2 + (γ + μ) ^ 2 + (γ + ν) ^ 2) / 2 : ℝ) : ℂ) ∧
      expect (siteReduce 1 ρ) ψ =
        ((1 - ((α + γ) ^ 2 + (α + δ) ^ 2 + (γ + ν) ^ 2 + (δ + ν) ^ 2) / 2 : ℝ) : ℂ) ∧
      expect (siteReduce 2 ρ) ψ =
        ((1 - ((α + β) ^ 2 + (α + δ) ^ 2 + (β + μ) ^ 2 + (δ + μ) ^ 2) / 2 : ℝ) : ℂ)) ∧
    ((∀ i, c i = 1 / 6) → ∀ i : Fin 3, expect (siteReduce i ρ) ψ = 7 / 9) := by sorry

end QCloneFan
