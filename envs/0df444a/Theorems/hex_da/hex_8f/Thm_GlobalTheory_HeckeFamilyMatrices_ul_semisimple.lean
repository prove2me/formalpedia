-- Prove2me | Theorems.hex_da.hex_8f.Thm_GlobalTheory_HeckeFamilyMatrices_ul_semisimple
-- name    : GlobalTheory.HeckeFamilyMatrices.ul_semisimple
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:05:46.483018+00:00
-- url     : https://prove2.me/theorems/da8f9c53-df9a-55c2-9a7e-ee07c9b29e81
-- title:
--   Hecke Family Matrices: ul semisimple
-- statement:
--   The Hecke Family Matrices construction uses the ul semisimple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SlashSmulPos.lean#L74-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SlashSmulPos.lean#L74-L112

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_93.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlSqSubMemOldformsGamma1Statement
import Definitions.hex_52.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlSemisimpleOnLOldSpaceStatement
import Definitions.hex_ef.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashSmulPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
noncomputable section
open GlobalTheory.HeckeFamilyMatrices.UlSemisimple

theorem GlobalTheory.HeckeFamilyMatrices.ul_semisimple : ∀ (N l k : ℕ), 5 ≤ N → l.Prime → ¬ l ∣ N → 3 ≤ k → ∀ (χ : DirichletCharacter ℂ N) (α : ℂ), α ^ 2 ≠ χ l * (l : ℂ) ^ (k - 1) → α ^ 2 ≠ χ l * (l : ℂ) ^ (k - 2) →
  ∀ f : CuspForm (Lev N l) (k : ℤ), (∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 (N * l) → ⇑f ∣[(k : ℤ)] γ = χ ((mat γ 1 1 : ℤ) : ZMod N) • ⇑f) →
  ∀ n : ℕ, (fun F => UlF (k : ℤ) l F - α • F)^[n] ⇑f = 0 → UlF (k : ℤ) l ⇑f = α • ⇑f := by sorry
