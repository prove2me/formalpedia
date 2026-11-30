-- Prove2me | Theorems.hex_a1.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_pairing_ofFamily
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.pairing_ofFamily
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:37:33.617936+00:00
-- url     : https://prove2.me/theorems/a11040ef-088f-4684-b1b6-205a1c18bac9
-- title:
--   Trace Form Dual System: pairing of Family
-- statement:
--   The Trace Form Dual System construction uses the pairing of Family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L207-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L207-L211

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
variable [Module.Finite (𝓞 E) Y] [Module.Projective (𝓞 E) Y]

theorem GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.pairing_ofFamily (β : balancedForms E Y) {ι : Type} [Fintype ι] (x : ι → Y)
    (hx : ∀ y : Module.Dual (𝓞 E) Y, (∀ i, y (x i) = 0) → y = 0) :
    pairing (Exponent.ofFamily x hx) β = ∑ i, quad β (x i) := by sorry
