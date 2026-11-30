-- Prove2me | Theorems.hex_b8.hex_21.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_isTestFunction_testDeriv
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.isTestFunction_testDeriv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:43:54.688412+00:00
-- url     : https://prove2.me/theorems/b82141a3-1ccd-5829-b9da-819197391d25
-- title:
--   Is Exp Lie Algebra: is Test Function test Deriv
-- statement:
--   The Is Exp Lie Algebra construction uses the is Test Function test Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Density.lean#L117-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Density.lean#L117-L143

import Mathlib
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory NormedSpace Set Filter Topology Metric
open scoped ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable (π : BanachRep G E)

theorem GroundTheory.Automorphic.IsExpLieAlgebra.isTestFunction_testDeriv {f : G → ℂ} (hf : h.IsTestFunction f) (X : 𝔤) :
    h.IsTestFunction (h.testDeriv X f) := by sorry
