-- Prove2me | Theorems.hex_d5.hex_81.Thm_GlobalTheory_FinGL_GGFree_finrank_le_one_of_comm
-- name    : GlobalTheory.FinGL.GGFree.finrank_le_one_of_comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:13:38.590464+00:00
-- url     : https://prove2.me/theorems/d5816d49-9498-52cc-9aad-e67414ad9f6c
-- title:
--   GGFree: finrank le one of comm
-- statement:
--   The GGFree construction uses the finrank le one of comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerSpaceDimFiniteGLLeOne.lean#L76-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WhittakerSpaceDimFiniteGLLeOne.lean#L76-L122

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_75.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimFiniteGLLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.GGFree
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (τ : Representation ℂ G V) (U : Subgroup G) [Fintype U] (χ : G → ℂ)

theorem GlobalTheory.FinGL.GGFree.finrank_le_one_of_comm [FiniteDimensional ℂ V] (hτ : τ.IsIrreducible) (h1 : χ 1 = 1)
    (hmul : ∀ u ∈ U, ∀ u' ∈ U, χ (u * u') = χ u * χ u')
    (hc : ∀ g h, avg τ U χ * τ g * avg τ U χ * τ h * avg τ U χ =
      avg τ U χ * τ h * avg τ U χ * τ g * avg τ U χ) :
    finrank ℂ (eig τ U χ) ≤ 1 := by sorry
