-- Prove2me | Theorems.hex_ba.hex_9f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_DualSystem_apply_eq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.DualSystem.apply_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:38:27.784696+00:00
-- url     : https://prove2.me/theorems/ba9fb5fb-3abf-434b-9782-c72f7ac51022
-- title:
--   Dual System: apply eq
-- statement:
--   The Dual System construction uses the apply eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L88-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L88-L96

import Mathlib
import Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_TraceFormDualSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
variable (Y : Type) [AddCommGroup Y] [Module (𝓞 E) Y]
variable {E Y}
variable (E Y)
variable {E Y}
variable (E Y)
variable {E Y}

theorem GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.DualSystem.apply_eq (D : DualSystem E Y) (β : balancedForms E Y) (x x' : Y) :
    β.1 x x' = ∑ j, ∑ k, β.1 ((D.y j x * bar E (D.y k x')) • D.e j) (D.e k) := by sorry
