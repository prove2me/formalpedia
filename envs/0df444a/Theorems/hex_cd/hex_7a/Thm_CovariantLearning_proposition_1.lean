-- Prove2me | Theorems.hex_cd.hex_7a.Thm_CovariantLearning_proposition_1
-- name    : CovariantLearning.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:53:31.001246+00:00
-- url     : https://prove2.me/theorems/cd7ac07e-c7a4-5da9-a8f5-12b5d4a09ef4
-- title:
--   Proposition 1 — Hayashi measurement: infidelity > ε² with probability ≤ η once t ≥ ⌈(2(q−1)+8log(1/η))/ε²⌉
-- statement:
--   **Proposition 1** (high-probability guarantee for the Hayashi measurement), arXiv:2609.39280v1, p. 9. For integers `q ≥ 2`, `t ≥ 1`, `0 < ε, η < 1` with `t ≥ ⌈(2(q - 1) + 8 log(1/η))/ε²⌉`, and every unit vector `ψ ∈ ℂ^q`, the outcome `u` of the Hayashi measurement on `|ψ⟩^{⊗t}` satisfies `Prob[1 - |⟨ψ|u⟩|² > ε²] ≤ η`.
--
--   Differences from the source:
--   - encoding: the Hayashi POVM H_{t,q}(du) with du the normalized Haar measure on the unit sphere of ℂ^q → the outcome law D_{t,q}⟨u^{⊗t}|ρ|u^{⊗t}⟩ du with du the law of g/‖g‖₂ for a standard complex Gaussian vector g; reason: the direction of a standard complex Gaussian vector is uniformly distributed on the sphere; same measure
--   - encoding: t ≥ ⌈(2(q−1)+8 log(1/η))/ε²⌉ → ⌈·⌉ taken in ℤ and compared with t; reason: same condition
-- source:
--   arXiv:2609.39280v1, Proposition 1, p. 9

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Proposition 1** (high-probability guarantee for the Hayashi measurement),
arXiv:2609.39280v1, p. 9. For integers `q ≥ 2`, `t ≥ 1`, `0 < ε, η < 1` with
`t ≥ ⌈(2(q - 1) + 8 log(1/η))/ε²⌉`, and every unit vector `ψ ∈ ℂ^q`, the outcome `u` of the
Hayashi measurement on `|ψ⟩^{⊗t}` satisfies `Prob[1 - |⟨ψ|u⟩|² > ε²] ≤ η`. -/
theorem proposition_1 (q t : ℕ) (hq : 2 ≤ q) (ht : 1 ≤ t) (ε η : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hη : 0 < η) (hη1 : η < 1)
    (hT : ⌈(2 * ((q : ℝ) - 1) + 8 * Real.log (1 / η)) / ε ^ 2⌉ ≤ (t : ℤ))
    (ψ : Fin q → ℂ) (hψ : vnorm ψ = 1) :
    hayashiPure t ψ {u | ε ^ 2 < 1 - Complex.normSq (star ψ ⬝ᵥ u)} ≤ ENNReal.ofReal η := by sorry

end CovariantLearning
