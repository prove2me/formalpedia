-- Prove2me | Theorems.hex_d4.hex_8b.Thm_PositivityTheory_KB_SimplicialChains_eq_of_single
-- name    : PositivityTheory.KB.SimplicialChains.eq_of_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:20:36.330794+00:00
-- url     : https://prove2.me/theorems/d48be9e5-a609-43ce-be52-c2d04bdcc780
-- title:
--   Simplicial Chains: eq of single
-- statement:
--   The Simplicial Chains construction uses the eq of single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L19-L22

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SimplicialChains

theorem PositivityTheory.KB.SimplicialChains.eq_of_single {α M : Type} [AddCommGroup M] [Module ℝ M] (φ ψ : (α →₀ ℝ) →ₗ[ℝ] M)
    (h : ∀ t, φ (Finsupp.single t 1) = ψ (Finsupp.single t 1)) (c : α →₀ ℝ) : φ c = ψ c := by sorry
