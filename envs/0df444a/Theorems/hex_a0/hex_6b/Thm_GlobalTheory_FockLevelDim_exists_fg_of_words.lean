-- Prove2me | Theorems.hex_a0.hex_6b.Thm_GlobalTheory_FockLevelDim_exists_fg_of_words
-- name    : GlobalTheory.FockLevelDim.exists_fg_of_words
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:58:15.638161+00:00
-- url     : https://prove2.me/theorems/a06b5f2f-9c16-55ed-9133-cd30e0256255
-- title:
--   Fock Level Dim: exists fg of words
-- statement:
--   The Fock Level Dim construction uses the exists fg of words property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiniteDimensionalThetaFunctionsLevelFockDegree.lean#L90-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiniteDimensionalThetaFunctionsLevelFockDegree.lean#L90-L105

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_5a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFockVacAtOfIsThetaAt
import Definitions.hex_80.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousIsotropicSandwichMeanTranslation
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteDimensionalThetaFunctionsLevelFockDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FockLevelDim
open Complex
open scoped Real Topology

theorem GlobalTheory.FockLevelDim.exists_fg_of_words {M ι : Type} [AddCommGroup M] [Module ℂ M] [Finite ι] (P : Submodule ℂ M)
    (A : ι → M →ₗ[ℂ] M) (a : ι → M → M) (ha : ∀ i, ∀ f ∈ P, A i f = a i f) (hP : ∀ i, ∀ f ∈ P, a i f ∈ P)
    (h0 : (P ⊓ LinearMap.ker (LinearMap.pi A)).FG) (N : ℕ) : ∃ V : Submodule ℂ M, V.FG ∧
      ∀ f ∈ P, (∀ l : List ι, l.length = N → l.foldr (fun i g => a i g) f = 0) → f ∈ V := by sorry
