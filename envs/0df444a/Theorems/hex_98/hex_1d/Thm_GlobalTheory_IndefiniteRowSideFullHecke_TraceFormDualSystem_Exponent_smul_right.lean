-- Prove2me | Theorems.hex_98.hex_1d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_Exponent_smul_right
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.Exponent.smul_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:37:24.058352+00:00
-- url     : https://prove2.me/theorems/981d114b-3c49-48d0-a728-75aee0b2e282
-- title:
--   Exponent: smul right
-- statement:
--   The Exponent construction uses the smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L55-L59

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.Exponent.smul_right (l : Exponent E Y) (a : 𝓞 E) (y y' : Module.Dual (𝓞 E) Y) :
    l.form y (a • y') = bar E a * l.form y y' := by sorry
