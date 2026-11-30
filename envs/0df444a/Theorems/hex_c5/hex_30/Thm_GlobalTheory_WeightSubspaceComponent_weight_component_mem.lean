-- Prove2me | Theorems.hex_c5.hex_30.Thm_GlobalTheory_WeightSubspaceComponent_weight_component_mem
-- name    : GlobalTheory.WeightSubspaceComponent.weight_component_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:21:45.241316+00:00
-- url     : https://prove2.me/theorems/c53012e5-aab4-5262-9515-29067b434424
-- title:
--   Weight Subspace Component: weight component mem
-- statement:
--   The Weight Subspace Component construction uses the weight component mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WeightComponentMem.lean#L16-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WeightComponentMem.lean#L16-L47

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_2c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeightComponentMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.WeightSubspaceComponent
open Formalism.BasicNotions.TH

theorem GlobalTheory.WeightSubspaceComponent.weight_component_mem {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (act : Mat p q →ₗ[ℂ] Module.End ℂ V) (N : Submodule ℂ V)
    (hN : ∀ (a : Ix p q), ∀ x ∈ N, act (Eab a a) x ∈ N)
    (S : Finset (Ix p q → ℚ)) (f : (Ix p q → ℚ) → V)
    (hf : ∀ ν, f ν ∈ wtSub act ν) (hS : ∑ ν ∈ S, f ν ∈ N) : ∀ ν ∈ S, f ν ∈ N := by sorry
