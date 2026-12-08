-- Prove2me | Theorems.hex_5d.hex_c2.Thm_QCloneFan_eq_209
-- name    : QCloneFan.eq_209
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:15:36.082614+00:00
-- url     : https://prove2.me/theorems/5dc27d2f-0b08-52af-9720-31e6d2049736
-- title:
--   Eqs. (206)-(209) — trine-state minimal set: F_A(φ) of form (208); maximizers have λ₁ = λ₂ = 0 (corrected: λ₂ typo)
-- statement:
--   Economic symmetric `1 → 2` cloners (206) `|0⟩ ↦ a|00⟩ + b|01⟩ + c|10⟩ + d|11⟩`, `|1⟩ ↦ e|00⟩ + f|01⟩ + g|10⟩ + h|11⟩` (images orthonormal, `b = c`, `f = g`). (i) For every such cloner and every `φ`, the fidelity of output `A` on `(|0⟩ + e^{iφ}|1⟩)/√2` is (208) `F_A(φ) = λ₁cos(2φ + ψ₁) + λ₂cos(φ + ψ₂) + λ₃` with `λ₁ = |ec* + fd*|/2`, `ψ₁ = arg(ec* + fd*)`, `λ₂ = |ac* + eg* + bd* + fh*|/2` (the printed `ψ₂` is a typo for `λ₂`), `ψ₂ = arg(ac* + eg* + bd* + fh*)`, `λ₃ = 1/2 + Re(ag* + bh*)/2`. (ii) Among the cloners that clone the three states `φ = 0, 2π/3, 4π/3` equally well, the common fidelity has a maximum, and every cloner attaining it has `λ₁ = λ₂ = 0`, hence `F_A(φ) = λ₃` for every `φ` (209): it is phase covariant.
--
--   Differences from the source:
--   - correction: "ψ₂ = ½|ac* + eg* + bd* + fh*|" → λ₂ = |ac* + eg* + bd* + fh*|/2; reason: ψ₂ is printed twice; the first is the modulus λ₂ (checked numerically against (207))
--   - reading: "F reaches its maximum value if and only if λ₁ = λ₂ = 0" → the maximum of the common fidelity exists and every machine attaining it has λ₁ = λ₂ = 0; reason: the converse direction is false as a literal "iff" (λ₁ = λ₂ = 0 does not force maximality); the forward direction is what the text uses (numerically confirmed)
--   - encoding: complex a, …, h with the stated constraints → m : Fin 8 → ℂ with econValid; reason: the eight amplitudes of (206)
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. V.H, Eqs. (206)-(209), p. 47

import Mathlib
import Definitions.hex_1a.hex_83.Def_QCloneFan_PhaseCovariant

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. V.H, Eqs. (206)-(209)** (arXiv:1301.2956v4, pp. 47-48). Economic symmetric `1 → 2`
cloners (206) `|0⟩ ↦ a|00⟩ + b|01⟩ + c|10⟩ + d|11⟩`, `|1⟩ ↦ e|00⟩ + f|01⟩ + g|10⟩ + h|11⟩` (images
orthonormal, `b = c`, `f = g`). (i) For every such cloner and every `φ`, the fidelity of output `A` on
`(|0⟩ + e^{iφ}|1⟩)/√2` is (208) `F_A(φ) = λ₁cos(2φ + ψ₁) + λ₂cos(φ + ψ₂) + λ₃` with
`λ₁ = |ec* + fd*|/2`, `ψ₁ = arg(ec* + fd*)`, `λ₂ = |ac* + eg* + bd* + fh*|/2` (the printed `ψ₂` is a
typo for `λ₂`), `ψ₂ = arg(ac* + eg* + bd* + fh*)`, `λ₃ = 1/2 + Re(ag* + bh*)/2`. (ii) Among the
cloners that clone the three states `φ = 0, 2π/3, 4π/3` equally well, the common fidelity has a
maximum, and every cloner attaining it has `λ₁ = λ₂ = 0`, hence `F_A(φ) = λ₃` for every `φ` (209):
it is phase covariant. -/
theorem eq_209 :
    (∀ (m : Fin 8 → ℂ), econValid m → ∀ φ : ℝ,
      econFA m φ = ‖econZ1 m‖ / 2 * Real.cos (2 * φ + Complex.arg (econZ1 m)) +
        ‖econZ2 m‖ / 2 * Real.cos (φ + Complex.arg (econZ2 m)) + econLam3 m) ∧
    let Adm : Set (Fin 8 → ℂ) := {m | econValid m ∧ econFA m 0 = econFA m (2 * Real.pi / 3) ∧
      econFA m 0 = econFA m (4 * Real.pi / 3)}
    ∃ t : ℝ, IsGreatest ((fun m => econFA m 0) '' Adm) t ∧
      ∀ m ∈ Adm, econFA m 0 = t →
        ‖econZ1 m‖ / 2 = 0 ∧ ‖econZ2 m‖ / 2 = 0 ∧ ∀ φ : ℝ, econFA m φ = econLam3 m := by sorry

end QCloneFan
