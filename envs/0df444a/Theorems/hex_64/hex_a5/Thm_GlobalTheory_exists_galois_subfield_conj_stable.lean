-- Prove2me | Theorems.hex_64.hex_a5.Thm_GlobalTheory_exists_galois_subfield_conj_stable
-- name    : GlobalTheory.exists_galois_subfield_conj_stable
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T20:16:38.88936+00:00
-- url     : https://prove2.me/theorems/64a59820-6b67-526d-9e2f-a735a7ce6842
-- title:
--   Global Theory: exists galois subfield conj stable
-- statement:
--   The Global Theory construction uses the exists galois subfield conj stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGaloisSubfieldConjStable.lean#L8-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGaloisSubfieldConjStable.lean#L8-L47

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_12.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGaloisSubfieldConjStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory

theorem GlobalTheory.exists_galois_subfield_conj_stable (S : Finset ℂ) (hS : ∀ z ∈ S, IsAlgebraic ℚ z) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧ (∀ z ∈ S, z ∈ K) ∧
      Complex.I ∈ K ∧ ∀ z ∈ K, starRingEnd ℂ z ∈ K := by sorry
