-- Prove2me | Theorems.hex_9a.hex_de.Thm_GlobalTheory_FinGL_Mir_card_mul_finrank_eig
-- name    : GlobalTheory.FinGL.Mir.card_mul_finrank_eig
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:16:43.293057+00:00
-- url     : https://prove2.me/theorems/9ade8939-494d-4f9b-af3b-0fb8d45d9148
-- title:
--   Mir: card mul finrank eig
-- statement:
--   The Mir construction uses the card mul finrank eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L47-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L47-L75

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Mir
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {G V F : Type} [Group G] [AddCommGroup V] [Module ℂ V] [Field F]

theorem GlobalTheory.FinGL.Mir.card_mul_finrank_eig [FiniteDimensional ℂ V] [Finite G] (τ : Representation ℂ G V) (ψ : AddChar F ℂ)
    (K : Subgroup G) [Fintype K] (f : G → F) (hf : ∀ x ∈ K, ∀ y ∈ K, f (x * y) = f x + f y) :
    (Fintype.card K : ℂ) * finrank ℂ (eig τ K fun g => ψ (f g)) =
      ∑ k : K, ψ (-f k) * LinearMap.trace ℂ V (τ k) := by sorry
