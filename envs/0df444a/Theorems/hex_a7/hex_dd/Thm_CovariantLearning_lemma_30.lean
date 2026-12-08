-- Prove2me | Theorems.hex_a7.hex_dd.Thm_CovariantLearning_lemma_30
-- name    : CovariantLearning.lemma_30
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:01:41.774044+00:00
-- url     : https://prove2.me/theorems/a7dd65ce-5498-5d32-b81c-3e8e96f58aa6
-- title:
--   Lemma 30 — existence of hard input Young sectors Y_hard with the Θ_d/O_d estimates (585)-(586)
-- statement:
--   **Lemma 30** (input Young sectors for hard families), arXiv:2609.39280v1, p. 83. For each `d ≥ 2` there is `k₁(d)` such that for every `k ≥ k₁(d)` some set `Y_hard` of Young diagrams `µ ⊢_d k` satisfies, with constants depending only on `d`: `r_{Y_hard}/d^k = Θ_d(1)`, `d_µ m^{(d)}_µ / r_{Y_hard} = Θ_d(k^{-(d-1)/2})` for all `µ ∈ Y_hard`, `D_{Y_hard} = Θ_d(k^{d⁴-d²})`, `Σ_{µ ∈ Y_hard} Σ_ν w²_{µν}/D_{Y_hard} = O_d(k^{-(d-1)/2})` and `max_{µ ∈ Y_hard} Σ_ν c_ν w_{µν}/D_{Y_hard} = O_d(k^{-(d-1)/2})`.
--
--   Differences from the source:
--   - reading: Landau notation O, Θ, Ω (and poly, polylog) → explicit existential constants chosen before every parameter they do not carry as a subscript; reason: Sec. 2.1 convention for O_x; poly/polylog read as C·(sum of the arguments + 2)^c resp. C·(log(…))^c
--   - encoding: Y_hard ⊂ {µ ⊢_d k}; max over µ ∈ Y_hard → a nonempty Finset of Partition d k; the max bound as a bound for every µ ∈ Y_hard; reason: max ≤ x iff every term ≤ x; nonemptiness is implicit in r_Y/d^k = Θ_d(1)
-- source:
--   arXiv:2609.39280v1, Lemma 30, p. 83

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_09.hex_47.Def_CovariantLearning_SchurWeyl

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Lemma 30** (input Young sectors for hard families), arXiv:2609.39280v1, p. 83. For each
`d ≥ 2` there is `k₁(d)` such that for every `k ≥ k₁(d)` some set `Y_hard` of Young diagrams
`µ ⊢_d k` satisfies, with constants depending only on `d`: `r_{Y_hard}/d^k = Θ_d(1)`,
`d_µ m^{(d)}_µ / r_{Y_hard} = Θ_d(k^{-(d-1)/2})` for all `µ ∈ Y_hard`, `D_{Y_hard} = Θ_d(k^{d⁴-d²})`,
`Σ_{µ ∈ Y_hard} Σ_ν w²_{µν}/D_{Y_hard} = O_d(k^{-(d-1)/2})` and
`max_{µ ∈ Y_hard} Σ_ν c_ν w_{µν}/D_{Y_hard} = O_d(k^{-(d-1)/2})`. -/
theorem lemma_30 (d : ℕ) (hd : 2 ≤ d) :
    ∃ (k₁ : ℕ) (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ k : ℕ, k₁ ≤ k →
      ∃ Y : Finset (QAlgorithms.Schur.Partition d k), Y.Nonempty ∧
        let e : ℝ := -(((d : ℝ) - 1) / 2)
        (c ≤ rY Y / (d : ℝ) ^ k ∧ rY Y / (d : ℝ) ^ k ≤ C) ∧
        (∀ μ ∈ Y, c * (k : ℝ) ^ e ≤ (dimS μ : ℝ) * multU μ / rY Y ∧
          (dimS μ : ℝ) * multU μ / rY Y ≤ C * (k : ℝ) ^ e) ∧
        (c * (k : ℝ) ^ (d ^ 4 - d ^ 2) ≤ DY Y ∧ DY Y ≤ C * (k : ℝ) ^ (d ^ 4 - d ^ 2)) ∧
        (∑ μ ∈ Y, ∑ ν : QAlgorithms.Schur.Partition k k, wCoef μ ν ^ 2) / DY Y ≤ C * (k : ℝ) ^ e ∧
        (∀ μ ∈ Y, (∑ ν : QAlgorithms.Schur.Partition k k, cNu Y ν * wCoef μ ν) / DY Y ≤
          C * (k : ℝ) ^ e) := by sorry

end CovariantLearning
