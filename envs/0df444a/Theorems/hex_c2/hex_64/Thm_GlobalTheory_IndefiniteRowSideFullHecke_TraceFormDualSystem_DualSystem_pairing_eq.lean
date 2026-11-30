-- Prove2me | Theorems.hex_c2.hex_64.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_DualSystem_pairing_eq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.DualSystem.pairing_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:37:53.662359+00:00
-- url     : https://prove2.me/theorems/c2645624-7036-4a19-96f6-397a34535a87
-- title:
--   Dual System: pairing eq
-- statement:
--   The Dual System construction uses the pairing eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L132-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L132-L136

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.DualSystem.pairing_eq (D D' : DualSystem E Y) (l : Exponent E Y)
    (β : balancedForms E Y) : D.pairing l β = D'.pairing l β := by sorry
