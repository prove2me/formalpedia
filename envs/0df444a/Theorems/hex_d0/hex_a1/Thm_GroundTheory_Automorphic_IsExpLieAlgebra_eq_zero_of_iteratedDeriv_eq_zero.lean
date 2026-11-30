-- Prove2me | Theorems.hex_d0.hex_a1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_eq_zero_of_iteratedDeriv_eq_zero
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.eq_zero_of_iteratedDeriv_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:43:51.102817+00:00
-- url     : https://prove2.me/theorems/d0a18275-965c-5196-8d02-3e82bc409d25
-- title:
--   Is Exp Lie Algebra: eq zero of iterated Deriv eq zero
-- statement:
--   The Is Exp Lie Algebra construction uses the eq zero of iterated Deriv eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/Analytic.lean#L122-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/Analytic.lean#L122-L130

import Mathlib
import Definitions.hex_e9.hex_57.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_df.hex_d0.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Analytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Filter Topology Polynomial
open scoped ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (π : BanachRep G E)

theorem GroundTheory.Automorphic.IsExpLieAlgebra.eq_zero_of_iteratedDeriv_eq_zero {f : ℝ → ℂ} (hf : AnalyticOnNhd ℝ f Set.univ)
    (h0 : ∀ k : ℕ, iteratedDeriv k f 0 = 0) (t : ℝ) : f t = 0 := by sorry
