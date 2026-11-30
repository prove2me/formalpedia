-- Prove2me | Theorems.hex_8a.hex_cf.Thm_GlobalTheory_T_exists_kummer_generator_of_locallyConstant_hom
-- name    : GlobalTheory.T.exists_kummer_generator_of_locallyConstant_hom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:03:54.354332+00:00
-- url     : https://prove2.me/theorems/8acf4aaa-8a20-57ce-a7f7-25d998531367
-- title:
--   T: exists kummer generator of locally Constant hom
-- statement:
--   The T construction uses the exists kummer generator of locally Constant hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerGeneratorOfCharStatement.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KummerGeneratorOfCharStatement.lean#L6-L10

import Mathlib
import Definitions.hex_48.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerGeneratorOfChar
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_c6.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerGeneratorOfCharStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_kummer_generator_of_locallyConstant_hom : ∀ (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] (N : ℕ) (ζ : Ω), 0 < N →
  IsPrimitiveRoot ζ N → (∀ g : Ω ≃ₐ[K] Ω, g ζ = ζ) → ∀ (E : IntermediateField K Ω) (χ : (Ω ≃ₐ[K] Ω) → ZMod N),
  IsLocallyConstant χ → (∀ g ∈ E.fixingSubgroup, ∀ h ∈ E.fixingSubgroup, χ (g * h) = χ g + χ h) →
  ∃ θ : Ω, θ ≠ 0 ∧ θ ^ N ∈ E ∧ ∀ g ∈ E.fixingSubgroup, g θ = ζ ^ (χ g).val * θ := by sorry
