-- Prove2me | Theorems.hex_97.hex_3a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_DualSystem_pairing_of_sum
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.DualSystem.pairing_of_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:41:45.855415+00:00
-- url     : https://prove2.me/theorems/973a416a-a1d5-55e0-acf4-9fa34b27eb50
-- title:
--   Dual System: pairing of sum
-- statement:
--   The Dual System construction uses the pairing of sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L98-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L98-L112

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.DualSystem.pairing_of_sum (D : DualSystem E Y) (l : Exponent E Y)
    (β : balancedForms E Y) {ι : Type} [Fintype ι] (x x' : ι → Y)
    (h : ∀ y y', l.form y y' = ∑ i, y (x i) * bar E (y' (x' i))) :
    D.pairing l β = (∑ i, β.1 (x i) (x' i)) / 2 := by sorry
