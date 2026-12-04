-- Prove2me | Theorems.hex_d6.hex_2f.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_integrable_mul_test
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.integrable_mul_test
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:21:51.199522+00:00
-- url     : https://prove2.me/theorems/d62f4328-0ad5-574a-85f2-853f0e767644
-- title:
--   Is Exp Lie Algebra: integrable mul test
-- statement:
--   The Is Exp Lie Algebra construction uses the integrable mul test property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GKModules/KernelCalculus.lean#L57-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GKModules/KernelCalculus.lean#L57-L60

import Mathlib
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Definitions.hex_e0.hex_c0.Def_GroundTheory_AutomorphicForms_GKModules_KernelCalculus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff Manifold
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
open GroundTheory.Automorphic.IsExpLieAlgebra
variable (h : IsExpLieAlgebra G 𝔤)
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.IsExpLieAlgebra.integrable_mul_test {Ψ : G → ℂ} (hΨ : Continuous Ψ) {γ : G → ℂ}
    (hγ : h.IsTestFunction γ) (g : G) : Integrable (fun y => Ψ (g * y) * γ y) μ := by sorry
