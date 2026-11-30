-- Prove2me | Theorems.hex_58.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Flat_mem_of_fixed_aut
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.mem_of_fixed_aut
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:04:05.825019+00:00
-- url     : https://prove2.me/theorems/588295dd-a16b-4856-a4f2-e8390dceaac6
-- title:
--   Flat: mem of fixed aut
-- statement:
--   The Flat construction uses the mem of fixed aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FixedByAutomorphismsMemField.lean#L95-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FixedByAutomorphismsMemField.lean#L95-L104

import Mathlib
import Definitions.hex_9b.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ExtensionEmbeddings_ExtEmb
import Definitions.hex_cc.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FixedByAutomorphismsMemField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Cardinal Polynomial IntermediateField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.mem_of_fixed_aut : ∀ (F : IntermediateField ℚ ℂ) (c : ℂ), FiniteDimensional ℚ F →
    (∀ g : ℂ ≃+* ℂ, (∀ a ∈ F, g a = a) → g c = c) → c ∈ F := by sorry
