-- Prove2me | Theorems.hex_a9.hex_f4.Thm_SpecBeyondKW_lemma_3_4
-- name    : SpecBeyondKW.lemma_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:28:10.313913+00:00
-- url     : https://prove2.me/theorems/a9f4dd20-1101-558e-9590-a883fb059842
-- title:
--   Lemma 3.4 — shifts, rescalings and sums of sub-gamma random variables
-- statement:
--   Suppose $X_1$ is $(v_1,c_1)$-sub-gamma and $X_2$ is $(v_2,c_2)$-sub-gamma (on the same probability space). Then:
--   1. for any $\Delta\in\mathbb R$, $X_1+\Delta$ is $(v_1,c_1)$-sub-gamma;
--   2. for any $\lambda\in\mathbb R$, $\lambda X_1$ is $(\lambda^2v_1,|\lambda|c_1)$-sub-gamma;
--   3. $X_1+X_2$ is $(2(v_1+v_2),2\max(c_1,c_2))$-sub-gamma.
--
--   Differences from the source:
--   - encoding: "for all |t| < 1/c" in Definition 3.3 → for all t with c·|t| < 1; reason: the same range for c > 0, and all t for c = 0 (the paper’s 1/0 = ∞)
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Lemma 3.4, p. 18 (PDF 18)

import Mathlib
import Definitions.hex_4a.hex_fd.Def_SpecBeyondKW_SubGamma

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

/-- **Lemma 3.4** (shifts, rescalings and sums of sub-gamma random variables), arXiv:2607.27117v1, p. 18.
If `X₁` is `(v₁, c₁)`-sub-gamma and `X₂` is `(v₂, c₂)`-sub-gamma (on one probability space `P`;
no independence), then (1) `X₁ + Δ` is `(v₁, c₁)`-sub-gamma for every `Δ ∈ ℝ`, (2) `λ X₁` is
`(λ² v₁, |λ| c₁)`-sub-gamma for every `λ ∈ ℝ`, and (3) `X₁ + X₂` is
`(2(v₁ + v₂), 2 max(c₁, c₂))`-sub-gamma. -/
theorem lemma_3_4 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X₁ X₂ : Ω → ℝ)
    (v₁ c₁ v₂ c₂ : ℝ) (h₁ : IsSubGamma P X₁ v₁ c₁) (h₂ : IsSubGamma P X₂ v₂ c₂) :
    (∀ Δ : ℝ, IsSubGamma P (fun ω => X₁ ω + Δ) v₁ c₁) ∧
      (∀ lam : ℝ, IsSubGamma P (fun ω => lam * X₁ ω) (lam ^ 2 * v₁) (|lam| * c₁)) ∧
      IsSubGamma P (fun ω => X₁ ω + X₂ ω) (2 * (v₁ + v₂)) (2 * max c₁ c₂) := by sorry

end SpecBeyondKW
