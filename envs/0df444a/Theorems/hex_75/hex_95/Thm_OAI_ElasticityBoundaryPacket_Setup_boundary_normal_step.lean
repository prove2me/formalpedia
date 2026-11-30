-- Prove2me | Theorems.hex_75.hex_95.Thm_OAI_ElasticityBoundaryPacket_Setup_boundary_normal_step
-- name    : OAI.ElasticityBoundaryPacket.Setup.boundary_normal_step
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-26T10:21:08.282987+00:00
-- url     : https://prove2.me/theorems/7595bd06-85e4-4f74-973d-e812d9432f3a
-- title:
--   OAI.ElasticityBoundaryPacket.Setup.boundary_normal_step: intermediate lemma from OpenAI, Global Uniqueness for the Smooth Isotropic Elasticity Inverse Problem
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Elasticity.global_uniqueness`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Global Uniqueness for the Smooth Isotropic Elasticity Inverse Problem*, OpenAI Math Release, September 24, 2026, result family 372, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.ElasticityBoundaryPacket.Setup.boundary_normal_step` of [lean/OAI/MathematicalPhysics/Elasticity/BoundaryJets.lean](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/MathematicalPhysics/Elasticity/BoundaryJets.lean) at commit adc7f12, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.ElasticityBoundaryPacket`, with `open Set Filter`, `open scoped Topology BigOperators`, `open Elasticity ElasticityBoundaryNormalTaylor`):
--
--   ```lean
--   lemma Setup.boundary_normal_step (s : Setup Ω x) {l₁ m₁ l₂ m₂ : X → ℝ}
--       (hl₁ : ContDiff ℝ (⊤ : ℕ∞) l₁) (hm₁ : ContDiff ℝ (⊤ : ℕ∞) m₁)
--       (hl₂ : ContDiff ℝ (⊤ : ℕ∞) l₂) (hm₂ : ContDiff ℝ (⊤ : ℕ∞) m₂)
--       (ha₁ : Admissible Ω l₁ m₁) (ha₂ : Admissible Ω l₂ m₂)
--       (hO : IsOpen Ω) (hB : Bornology.IsBounded Ω) (hx : x∈closure Ω)
--       (hDN : DN Ω l₁ m₁=DN Ω l₂ m₂)
--       (n : ℕ) (hzl : ∀ k≤n, ∀ z∈frontier Ω, iteratedFDeriv ℝ k (l₁-l₂) z=0)
--       (hzm : ∀ k≤n, ∀ z∈frontier Ω, iteratedFDeriv ℝ k (m₁-m₂) z=0)
--       {r : ℝ} (hK : s.K=Metric.closedBall 0 r) :
--       normalJet (n+1) (s.chartFunction (l₁-l₂)) 0=0 ∧
--         normalJet (n+1) (s.chartFunction (m₁-m₂)) 0=0
--   ```
--
--   **Definitions.** The statement is written with `OAI.ElasticityBoundaryNormalTaylor.Y`, `OAI.ElasticityBoundaryNormalTaylor.normalJet`, `OAI.ElasticityBoundaryPacket.I`, `OAI.ElasticityBoundaryPacket.Setup`, `OAI.ElasticityBoundaryPacket.X` and `OAI.ElasticityBoundaryPacket.Setup.chartFunction` (definitions bundle `OAIQ6El001` of this split); `OAI.Elasticity.Admissible`, `OAI.Elasticity.BoundaryData` and `OAI.Elasticity.DN` (the published bundle `Def_ElasticityUniqueness`).
--
--   **Used by.** The proof of `OAI.ElasticityBoundaryPacket.boundary_jets_global` of this split imports it.
-- source:
--   OpenAI, Global Uniqueness for the Smooth Isotropic Elasticity Inverse Problem, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 372; paper: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Global-Uniqueness-for-the-Smooth-Isotropic-Elasticity-Inverse-Problem-September-24-2026/article.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/MathematicalPhysics/Elasticity/BoundaryJets.lean (declaration OAI.ElasticityBoundaryPacket.Setup.boundary_normal_step)

import Mathlib
import Definitions.hex_9e.hex_ed.Def_ElasticityUniqueness
import Definitions.hex_7f.hex_98.Def_OAIQ6El001

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace ElasticityBoundaryPacket
open Elasticity ElasticityBoundaryNormalTaylor
variable {Ω : Set X} {x : X}

lemma Setup.boundary_normal_step (s : Setup Ω x) {l₁ m₁ l₂ m₂ : X → ℝ}
    (hl₁ : ContDiff ℝ (⊤ : ℕ∞) l₁) (hm₁ : ContDiff ℝ (⊤ : ℕ∞) m₁)
    (hl₂ : ContDiff ℝ (⊤ : ℕ∞) l₂) (hm₂ : ContDiff ℝ (⊤ : ℕ∞) m₂)
    (ha₁ : Admissible Ω l₁ m₁) (ha₂ : Admissible Ω l₂ m₂)
    (hO : IsOpen Ω) (hB : Bornology.IsBounded Ω) (hx : x∈closure Ω)
    (hDN : DN Ω l₁ m₁=DN Ω l₂ m₂)
    (n : ℕ) (hzl : ∀ k≤n, ∀ z∈frontier Ω, iteratedFDeriv ℝ k (l₁-l₂) z=0)
    (hzm : ∀ k≤n, ∀ z∈frontier Ω, iteratedFDeriv ℝ k (m₁-m₂) z=0)
    {r : ℝ} (hK : s.K=Metric.closedBall 0 r) :
    normalJet (n+1) (s.chartFunction (l₁-l₂)) 0=0 ∧
      normalJet (n+1) (s.chartFunction (m₁-m₂)) 0=0 := by
  sorry

end ElasticityBoundaryPacket

end
end

end OAI
end
