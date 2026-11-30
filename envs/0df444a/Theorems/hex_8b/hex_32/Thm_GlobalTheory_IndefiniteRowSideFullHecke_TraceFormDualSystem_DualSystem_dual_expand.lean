-- Prove2me | Theorems.hex_8b.hex_32.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_DualSystem_dual_expand
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.DualSystem.dual_expand
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:41:08.896617+00:00
-- url     : https://prove2.me/theorems/8b325b17-6bb4-4001-a9f5-9da4a22455c2
-- title:
--   Dual System: dual expand
-- statement:
--   The Dual System construction uses the dual expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L114-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L114-L120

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.DualSystem.dual_expand (D : DualSystem E Y) (y : Module.Dual (𝓞 E) Y) :
    y = ∑ j, y (D.e j) • D.y j := by sorry
