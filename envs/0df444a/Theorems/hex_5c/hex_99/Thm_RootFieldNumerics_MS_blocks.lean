-- Prove2me | Theorems.hex_5c.hex_99.Thm_RootFieldNumerics_MS_blocks
-- name    : RootFieldNumerics.MS.blocks
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:15:28.144988+00:00
-- url     : https://prove2.me/theorems/5c992136-bd73-537c-8c30-a83e8181e8e1
-- title:
--   MS: blocks
-- statement:
--   The MS construction uses the blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/NormDetEq.lean#L91-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/NormDetEq.lean#L91-L114

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_96.hex_56.Def_Development_WeilBound_CoreStatements_FlagImmersions_NormDetEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics
open Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
open RootFieldNumerics.MS
variable {p q : ℕ} {Γ : Matrix (Fin p) (Fin p) ℂ} {C : Matrix (Fin q) (Fin q) ℂ} {M : Matrix (Fin p) (Fin (p + q)) ℂ}
  {P : Matrix (Fin q) (Fin (p + q)) ℂ} {S : Matrix (Fin (p + q)) (Fin (p + q)) ℂ}

theorem RootFieldNumerics.MS.blocks (hC : IsUnit C.det) (hS : S * S = 1) (h : Mᴴ * Γ * M - Pᴴ * C * P = S) :
    M * S * Pᴴ = 0 ∧ P * S * Pᴴ = -C⁻¹ ∧ ∀ (m : Type) (v : Matrix (Fin (p + q)) m ℂ), P * v = 0 → M * v = 0 → v = 0 := by sorry
