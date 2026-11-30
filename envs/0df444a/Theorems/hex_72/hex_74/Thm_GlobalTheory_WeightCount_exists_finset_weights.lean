-- Prove2me | Theorems.hex_72.hex_74.Thm_GlobalTheory_WeightCount_exists_finset_weights
-- name    : GlobalTheory.WeightCount.exists_finset_weights
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:03:19.805336+00:00
-- url     : https://prove2.me/theorems/72740e85-66ef-42df-a98a-35913d4bbc6c
-- title:
--   Weight Count: exists finset weights
-- statement:
--   The Weight Count construction uses the exists finset weights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankJointWeightSpaceEqOfCharpoly.lean#L101-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankJointWeightSpaceEqOfCharpoly.lean#L101-L119

import Mathlib
import Definitions.hex_21.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparatingElementRingHomModuleFiniteIntStatement
import Definitions.hex_d7.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankJointWeightSpaceEqOfCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.WeightCount
open Module

theorem GlobalTheory.WeightCount.exists_finset_weights {k V C : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [CommRing C] (ρ : C →+* Module.End k V) :
    ∃ S : Finset (C →+* k), ∀ ψ : C → k, (⨅ d, (ρ d).maxGenEigenspace (ψ d)) ≠ ⊥ →
      ∃ φ ∈ S, ⇑φ = ψ := by sorry
