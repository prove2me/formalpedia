-- Prove2me | Theorems.hex_c9.hex_47.Thm_GlobalTheory_JSW_isRapidInf_colU
-- name    : GlobalTheory.JSW.isRapidInf_colU
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:33.310958+00:00
-- url     : https://prove2.me/theorems/c947023d-1036-5a96-a73a-037114083419
-- title:
--   JSW: is Rapid Inf col U
-- statement:
--   The JSW construction uses the is Rapid Inf col U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzRapidDecayColumn.lean#L11-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzRapidDecayColumn.lean#L11-L84

import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_d5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzRapidDecayColumn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical MeasureTheory NumberField
open GlobalTheory GlobalTheory.JSW
open GlobalTheory.CuspRep

theorem GlobalTheory.JSW.isRapidInf_colU : ∀ {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ} (r : ℕ)
    (f : SchwartzMap (Fin a → GlobalTheory.CuspRep.Cinf E) ℂ),
    GlobalTheory.JSW.IsRapidInf (volume : Measure (Fin a → GlobalTheory.CuspRep.Cinf E)) (fun x => f x) (GlobalTheory.JSW.colU r) := by sorry
