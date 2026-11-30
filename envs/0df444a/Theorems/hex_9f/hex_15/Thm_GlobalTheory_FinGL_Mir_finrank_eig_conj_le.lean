-- Prove2me | Theorems.hex_9f.hex_15.Thm_GlobalTheory_FinGL_Mir_finrank_eig_conj_le
-- name    : GlobalTheory.FinGL.Mir.finrank_eig_conj_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:36:01.204234+00:00
-- url     : https://prove2.me/theorems/9f1599ac-1eca-57e5-b563-3c78d0ebb3a3
-- title:
--   Mir: finrank eig conj le
-- statement:
--   The Mir construction uses the finrank eig conj le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L28-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L28-L45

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

theorem GlobalTheory.FinGL.Mir.finrank_eig_conj_le [FiniteDimensional ℂ V] (τ : Representation ℂ G V) {S S' : Set G} {χ χ' : G → ℂ} (g : G)
    (h : ∀ s ∈ S', g⁻¹ * s * g ∈ S ∧ χ (g⁻¹ * s * g) = χ' s) :
    finrank ℂ (eig τ S χ) ≤ finrank ℂ (eig τ S' χ') := by sorry
