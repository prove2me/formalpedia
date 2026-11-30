-- Prove2me | Theorems.hex_84.hex_9a.Thm_GlobalTheory_IsoFix_iSup_finset_stable
-- name    : GlobalTheory.IsoFix.iSup_finset_stable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:55:08.438042+00:00
-- url     : https://prove2.me/theorems/849ad46a-ecc5-5481-8060-9b278383bfc1
-- title:
--   Iso Fix: i Sup finset stable
-- statement:
--   The Iso Fix construction uses the i Sup finset stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FixedVectorOfMemIsotypicComponent.lean#L30-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FixedVectorOfMemIsotypicComponent.lean#L30-L37

import Mathlib
import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FixedVectorOfMemIsotypicComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2 Formalism.AUTREP ReciprocityTheory.Aut NumberField
open GlobalTheory GlobalTheory.IsoFix
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.IsoFix.iSup_finset_stable (s : Finset (Submodule ℂ (GAf L n → W)))
    (hs : ∀ i ∈ s, ∀ h, ∀ f ∈ i, NG.rt L n h f ∈ i) (h : GAf L n) :
    ∀ f ∈ (⨆ i ∈ s, i), NG.rt L n h f ∈ (⨆ i ∈ s, i) := by sorry
