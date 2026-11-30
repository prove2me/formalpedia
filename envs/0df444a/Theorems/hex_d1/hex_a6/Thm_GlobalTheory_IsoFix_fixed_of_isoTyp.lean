-- Prove2me | Theorems.hex_d1.hex_a6.Thm_GlobalTheory_IsoFix_fixed_of_isoTyp
-- name    : GlobalTheory.IsoFix.fixed_of_isoTyp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:55:20.204239+00:00
-- url     : https://prove2.me/theorems/d1a69071-c809-4e01-a784-540fb1dfb42d
-- title:
--   Iso Fix: fixed of iso Typ
-- statement:
--   The Iso Fix construction uses the fixed of iso Typ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FixedVectorOfMemIsotypicComponent.lean#L82-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FixedVectorOfMemIsotypicComponent.lean#L82-L88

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

theorem GlobalTheory.IsoFix.fixed_of_isoTyp : ∀ {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {W : Type} [AddCommGroup W]
    [Module ℂ W] (ρ : Representation ℂ (GQ L n) W) (S : Submodule ℂ (GAf L n → W)) (K : Set (GAf L n)),
    NG.IsIrrRep ρ S → ∀ f ∈ NG.isoTyp ρ S, f ≠ 0 → (∀ κ ∈ K, NG.rt L n κ f = f) →
      ∃ f' ∈ S, f' ≠ 0 ∧ ∀ κ ∈ K, NG.rt L n κ f' = f' := by sorry
