-- Prove2me | Theorems.hex_be.hex_16.Thm_GlobalTheory_trdeg_le_of_map_mem_closure_algebraic_union
-- name    : GlobalTheory.trdeg_le_of_map_mem_closure_algebraic_union
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:42:40.509637+00:00
-- url     : https://prove2.me/theorems/be16516c-fdbe-4c35-9597-af8ebd91bc2b
-- title:
--   Global Theory: trdeg le of map mem closure algebraic union
-- statement:
--   The Global Theory construction uses the trdeg le of map mem closure algebraic union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrdegLeGenerators.lean#L8-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrdegLeGenerators.lean#L8-L63

import Mathlib
import Definitions.hex_77.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrdegLeGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField.algebraAdjoinAdjoin
open Cardinal
open GlobalTheory

theorem GlobalTheory.trdeg_le_of_map_mem_closure_algebraic_union
    {k K K' A : Type} [Field k] [Field K] [Field K'] [CommRing A] (ρ : k →+* K) (σ : K →+* K')
    (φ : A →+* K) (hφ : Subfield.closure (Set.range φ) = ⊤) (L₀ : Subfield K')
    (hL : ∀ z ∈ L₀, @IsAlgebraic k K' _ _ (σ.comp ρ).toAlgebra z) {d : ℕ} (cf : Fin d → K')
    (hcf : ∀ r, σ (φ r) ∈ Subfield.closure ((L₀ : Set K') ∪ Set.range cf)) :
    @Algebra.trdeg k K _ _ ρ.toAlgebra ≤ (d : Cardinal) := by sorry
