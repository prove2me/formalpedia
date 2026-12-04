-- Prove2me | Theorems.hex_4c.hex_24.Thm_GlobalTheory_T_schwartz_rapid_decay_column
-- name    : GlobalTheory.T.schwartz_rapid_decay_column
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:47.036555+00:00
-- url     : https://prove2.me/theorems/4c243f73-484f-58a5-93a1-1d96500c641f
-- title:
--   T: schwartz rapid decay column
-- statement:
--   The T construction uses the schwartz rapid decay column property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzRapidDecayColumnStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzRapidDecayColumnStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzRapidDecayColumn
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_6b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzRapidDecayColumnStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical MeasureTheory NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.schwartz_rapid_decay_column : ∀ {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ} (r : ℕ) (f : SchwartzMap (Fin a → GlobalTheory.CuspRep.Cinf E) ℂ), GlobalTheory.JSW.IsRapidInf (volume : Measure (Fin a → GlobalTheory.CuspRep.Cinf E)) (fun x => f x) (GlobalTheory.JSW.colU r) := by sorry
