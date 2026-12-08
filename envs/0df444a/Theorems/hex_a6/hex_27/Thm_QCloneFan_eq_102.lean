-- Prove2me | Theorems.hex_a6.hex_27.Thm_QCloneFan_eq_102
-- name    : QCloneFan.eq_102
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:11:32.495466+00:00
-- url     : https://prove2.me/theorems/a627f2ec-445b-5485-ae19-11e802c8e369
-- title:
--   Eqs. (101)-(102) — the 1 → 1+1+1 cloner (93) is the unified cloner at α = δ = α′/√6, … (corrected: parameter scale and (102))
-- statement:
--   For `d = 2`, real `α′, β′, γ′` with the normalization of (93), `α′² + β′² + γ′² + (2/d)(α′β′ + β′γ′ + α′γ′) = 1`, and every qubit `ψ`: the output of the `1 → 1+1+1` cloner (93) with the ancillas `R, S` traced out is (101) `(1/12){4|w₀⟩⟨w₀| + 2|w₁⟩⟨w₁| + 4|w₂⟩⟨w₂|}`, `|w₀⟩ = α′|ψ00⟩ + β′|0ψ0⟩ + γ′|00ψ⟩`, `|w₁⟩ = α′(|ψ01⟩+|ψ10⟩) + β′(|0ψ1⟩+|1ψ0⟩) + γ′(|01ψ⟩+|10ψ⟩)`, `|w₂⟩ = α′|ψ11⟩ + β′|1ψ1⟩ + γ′|11ψ⟩`; it equals the unified output `(1/2)T(|ψ⟩⟨ψ| ⊗ I ⊗ I)T†` at `α = δ = α′/√6`, `β = μ = β′/√6`, `γ = ν = γ′/√6` (corrected from the printed `α′/(2√3)`), where (102) reads `2α′²/3 = (α+δ)²`, `2α′² = 12αδ` (and likewise for `β′`, `γ′`); and the fidelities of (100) at these parameters are (94) with `d = 2`: `F_A = 1 − ½(β′² + γ′² + 2β′γ′/3)`, `F_B = 1 − ½(α′² + γ′² + 2α′γ′/3)`, `F_C = 1 − ½(α′² + β′² + 2α′β′/3)`.
--
--   Differences from the source:
--   - correction: α = δ = α′/(2√3), β = μ = β′/(2√3), γ = ν = γ′/(2√3) and (102) α′²/3 = (α+δ)², α′² = 12αδ → α = δ = α′/√6, β = μ = β′/√6, γ = ν = γ′/√6 and 2α′²/3 = (α+δ)², 2α′² = 12αδ (likewise β′, γ′); reason: with the printed values ½T(…)T† has trace 1/2 and differs from (101) (numerical check); with α′/√6 it equals (101) and (100) equals (94)
--   - correction: (97) with T on the right → ½T(…)T†; reason: as in eq_100
--   - encoding: the 1 → 1+1+1 cloner (93) at d = 2 → its output vector on A, B, C and ancillas (R, S); (101) via place3; reason: registers (A, B, C), (R, S)
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. III.D, Eqs. (101)-(102), p. 26

import Mathlib
import Definitions.hex_53.hex_61.Def_QCloneFan_Machines

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. III.D, Eqs. (101)-(102)** (arXiv:1301.2956v4, p. 26), corrected. For `d = 2`, real
`α′, β′, γ′` with the normalization of (93), `α′² + β′² + γ′² + (2/d)(α′β′ + β′γ′ + α′γ′) = 1`, and
every qubit `ψ`: the output of the `1 → 1+1+1` cloner (93) with the ancillas `R, S` traced out is
(101) `(1/12){4|w₀⟩⟨w₀| + 2|w₁⟩⟨w₁| + 4|w₂⟩⟨w₂|}`,
`|w₀⟩ = α′|ψ00⟩ + β′|0ψ0⟩ + γ′|00ψ⟩`, `|w₁⟩ = α′(|ψ01⟩+|ψ10⟩) + β′(|0ψ1⟩+|1ψ0⟩) + γ′(|01ψ⟩+|10ψ⟩)`,
`|w₂⟩ = α′|ψ11⟩ + β′|1ψ1⟩ + γ′|11ψ⟩`; it equals the unified output `(1/2)T(|ψ⟩⟨ψ| ⊗ I ⊗ I)T†` at
`α = δ = α′/√6`, `β = μ = β′/√6`, `γ = ν = γ′/√6` (corrected from the printed `α′/(2√3)`), where
(102) reads `2α′²/3 = (α+δ)²`, `2α′² = 12αδ` (and likewise for `β′`, `γ′`); and the fidelities of
(100) at these parameters are (94) with `d = 2`:
`F_A = 1 − ½(β′² + γ′² + 2β′γ′/3)`, `F_B = 1 − ½(α′² + γ′² + 2α′γ′/3)`,
`F_C = 1 − ½(α′² + β′² + 2α′β′/3)`. -/
theorem eq_102 (a' b' g' : ℝ) (hn : a' ^ 2 + b' ^ 2 + g' ^ 2 + (2 / 2) * (a' * b' + b' * g' + a' * g') = 1)
    (ψ : Fin 2 → ℂ) (hψ : IsUnitVec ψ) :
    let v := asym3Out a' b' g' ψ
    let ρ93 := QAlgorithms.traceRight (ketbra v v)
    let w : Fin 2 → Fin 2 → (Fin 3 → Fin 2) → ℂ := fun x y q =>
      (a' : ℂ) * place3 0 ψ ![x, y] q + (b' : ℂ) * place3 1 ψ ![x, y] q +
        (g' : ℂ) * place3 2 ψ ![x, y] q
    let w₀ := w 0 0
    let w₁ : (Fin 3 → Fin 2) → ℂ := fun q => w 0 1 q + w 1 0 q
    let w₂ := w 1 1
    let s := Real.sqrt 6
    let c : Fin 6 → ℝ := ![a' / s, b' / s, g' / s, a' / s, b' / s, g' / s]
    let ρ97 := (1 / 2 : ℂ) • (unifiedT c * siteOp 0 (ketbra ψ ψ) * (unifiedT c)ᴴ)
    ρ93 = (1 / 12 : ℂ) • ((4 : ℂ) • ketbra w₀ w₀ + (2 : ℂ) • ketbra w₁ w₁ + (4 : ℂ) • ketbra w₂ w₂) ∧
    ρ93 = ρ97 ∧
    (2 * a' ^ 2 / 3 = (c 0 + c 3) ^ 2 ∧ 2 * a' ^ 2 = 12 * c 0 * c 3 ∧
      2 * b' ^ 2 / 3 = (c 1 + c 4) ^ 2 ∧ 2 * b' ^ 2 = 12 * c 1 * c 4 ∧
      2 * g' ^ 2 / 3 = (c 2 + c 5) ^ 2 ∧ 2 * g' ^ 2 = 12 * c 2 * c 5) ∧
    expect (siteReduce 0 ρ97) ψ = ((1 - (b' ^ 2 + g' ^ 2 + 2 * b' * g' / 3) / 2 : ℝ) : ℂ) ∧
    expect (siteReduce 1 ρ97) ψ = ((1 - (a' ^ 2 + g' ^ 2 + 2 * a' * g' / 3) / 2 : ℝ) : ℂ) ∧
    expect (siteReduce 2 ρ97) ψ = ((1 - (a' ^ 2 + b' ^ 2 + 2 * a' * b' / 3) / 2 : ℝ) : ℂ) := by sorry

end QCloneFan
