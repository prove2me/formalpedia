-- Prove2me | Theorems.hex_ac.hex_89.Thm_GlobalTheory_NeedB_NormCob_norm_eq_prod
-- name    : GlobalTheory.NeedB.NormCob.norm_eq_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:01:11.405906+00:00
-- url     : https://prove2.me/theorems/ac89983e-a7ae-5f0f-b50a-42e953582e99
-- title:
--   Norm Cob: norm eq prod
-- statement:
--   The Norm Cob construction uses the norm eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerCarryCocycleCoboundaryOfNorms.lean#L54-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerCarryCocycleCoboundaryOfNorms.lean#L54-L79

import Mathlib
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerExponentOfGaloisElementIsKummerCharacter
import Definitions.hex_28.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCarryCocycleCoboundaryOfNorms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
open scoped IntermediateField
open GlobalTheory GlobalTheory.NeedB GlobalTheory.NeedB.NormCob
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem GlobalTheory.NeedB.NormCob.norm_eq_prod [CharZero K] [IsAlgClosure K Ω] {β : Ω} (σ : Ω ≃ₐ[K] Ω) (d : ℕ)
    (hinj : ∀ i < d, ∀ j < d, (σ ^ i) β = (σ ^ j) β → i = j)
    (hsurj : ∀ g : Ω ≃ₐ[K] Ω, ∃ j < d, g β = (σ ^ j) β) (γ : K⟮β⟯) :
    algebraMap K Ω (Algebra.norm K γ) = ∏ j ∈ Finset.range d, (σ ^ j) γ := by sorry
