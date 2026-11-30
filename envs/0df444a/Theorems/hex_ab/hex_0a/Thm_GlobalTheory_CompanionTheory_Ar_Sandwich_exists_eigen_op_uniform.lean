-- Prove2me | Theorems.hex_ab.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_Sandwich_exists_eigen_op_uniform
-- name    : GlobalTheory.CompanionTheory.Ar.Sandwich.exists_eigen_op_uniform
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:10:43.464907+00:00
-- url     : https://prove2.me/theorems/ab0ab785-50da-58db-b9ef-b0cf74c84c24
-- title:
--   Sandwich: exists eigen op uniform
-- statement:
--   The Sandwich construction uses the exists eigen op uniform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenProjectorDenominator.lean#L78-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenProjectorDenominator.lean#L78-L128

import Mathlib
import Definitions.hex_54.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExist
import Definitions.hex_ec.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenProjectorDenominator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sandwich
open NumberField Polynomial GlobalTheory.CompanionTheory.Ar
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.CompanionTheory.Ar.Sandwich.exists_eigen_op_uniform : ∀ (E : Type) [Field E] [NumberField E], ∃ D : ℕ, 0 < D ∧
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] (V : Type) [AddCommGroup V] [Module Ω V]
      (ρ : 𝓞 E →+* Module.End Ω V) (σ : 𝓞 E →+* Ω),
      ∃ T ∈ opRing ρ σ, (∀ v, T v ∈ eigSp ρ σ) ∧ ∀ v ∈ eigSp ρ σ, T v = (D : Ω) • v := by sorry
