-- Prove2me | Theorems.hex_b4.hex_e9.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TraceFormDualSystem_DualSystem_form_eq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.DualSystem.form_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:41:05.804498+00:00
-- url     : https://prove2.me/theorems/b4e94d9d-e1af-46ff-bde0-335b8ff17a98
-- title:
--   Dual System: form eq
-- statement:
--   The Dual System construction uses the form eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L122-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/TraceFormDualSystem.lean#L122-L130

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.TraceFormDualSystem.DualSystem.form_eq (D : DualSystem E Y) (l : Exponent E Y) (y y' : Module.Dual (𝓞 E) Y) :
    l.form y y' = ∑ p : Fin D.n × Fin D.n,
      y (l.form (D.y p.1) (D.y p.2) • D.e p.1) * bar E (y' (D.e p.2)) := by sorry
