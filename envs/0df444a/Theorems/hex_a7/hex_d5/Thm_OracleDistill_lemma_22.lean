-- Prove2me | Theorems.hex_a7.hex_d5.Thm_OracleDistill_lemma_22
-- name    : OracleDistill.lemma_22
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:51:02.759203+00:00
-- url     : https://prove2.me/theorems/a7d5803b-9f11-59fd-9765-4ccb1bd9836f
-- title:
--   Lemma 22 — closed-form minimizer and minimum of D(λ‖p) − H̄(λ) on [λ1,λ2]
-- statement:
--   (Minimizer and minimum of `D(·‖p) − H̄(·)` over an interval; arXiv:2609.31596v1, Lemma 22, p. 61). Let `0 < p ≤ 1/2` and `0 ≤ λ₁ ≤ λ₂ ≤ 1`. The function `D(λ‖p) − H̄(λ)` attains its minimum over `[λ₁, λ₂]` at `λ_min = min{max{λ*, λ₁}, λ₂}`, `λ* = √p/(√p + √(1−p))` (C59), and the minimum equals `D(λ₁‖p) − H̄(λ₁)` if `p ≤ λ₁²/(λ₁² + (1−λ₁)²)`, `D(λ₂‖p) − H̄(λ₂)` if `p ≥ λ₂²/(λ₂² + (1−λ₂)²)`, and `−log₂(1 + 2√(p(1−p)))` otherwise (C60).
--
--   Differences from the source:
--   - encoding: min over λ ∈ [λ₁, λ₂] of D(λ‖p) − H̄(λ) → an EReal infimum plus attainment at λ_min; reason: same value (finite for p ∈ (0, 1/2])
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 22, p. 61

import Mathlib
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 22** (Minimizer and minimum of `D(·‖p) − H̄(·)` over an interval; arXiv:2609.31596v1,
Lemma 22, p. 61). Let `0 < p ≤ 1/2` and `0 ≤ λ₁ ≤ λ₂ ≤ 1`. The function `D(λ‖p) − H̄(λ)` attains its
minimum over `[λ₁, λ₂]` at `λ_min = min{max{λ*, λ₁}, λ₂}`, `λ* = √p/(√p + √(1−p))` (C59), and the
minimum equals `D(λ₁‖p) − H̄(λ₁)` if `p ≤ λ₁²/(λ₁² + (1−λ₁)²)`, `D(λ₂‖p) − H̄(λ₂)` if
`p ≥ λ₂²/(λ₂² + (1−λ₂)²)`, and `−log₂(1 + 2√(p(1−p)))` otherwise (C60). -/
theorem lemma_22 (p l₁ l₂ : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (h0 : 0 ≤ l₁) (h12 : l₁ ≤ l₂)
    (h1 : l₂ ≤ 1) :
    let G : ℝ → EReal := fun l => klB l p - ((Hbar l : ℝ) : EReal)
    let ls : ℝ := Real.sqrt p / (Real.sqrt p + Real.sqrt (1 - p))
    let lmin : ℝ := min (max ls l₁) l₂
    (lmin ∈ Set.Icc l₁ l₂ ∧ ∀ l ∈ Set.Icc l₁ l₂, G lmin ≤ G l) ∧
      (⨅ l ∈ Set.Icc l₁ l₂, G l) =
        (if p ≤ l₁ ^ 2 / (l₁ ^ 2 + (1 - l₁) ^ 2) then G l₁
        else if l₂ ^ 2 / (l₂ ^ 2 + (1 - l₂) ^ 2) ≤ p then G l₂
        else ((-Real.logb 2 (1 + 2 * Real.sqrt (p * (1 - p))) : ℝ) : EReal)) := by sorry

end OracleDistill
