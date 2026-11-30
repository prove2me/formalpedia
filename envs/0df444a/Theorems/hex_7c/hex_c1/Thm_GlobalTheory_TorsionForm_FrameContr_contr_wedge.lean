-- Prove2me | Theorems.hex_7c.hex_c1.Thm_GlobalTheory_TorsionForm_FrameContr_contr_wedge
-- name    : GlobalTheory.TorsionForm.FrameContr.contr_wedge
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:31:26.495623+00:00
-- url     : https://prove2.me/theorems/7cc16a68-b7bc-5ee6-a036-b0743810242c
-- title:
--   Frame Contr: contr wedge
-- statement:
--   The Frame Contr construction uses the contr wedge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameMapContraction.lean#L33-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameMapContraction.lean#L33-L51

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Definitions.hex_bd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FrameContr
open GlobalTheory.ExtFunctor
variable {m : ℕ}

theorem GlobalTheory.TorsionForm.FrameContr.contr_wedge (k i : Fin m) (w : Ext m) :
    contr k (wedge i w) = (if k = i then (1 : ℂ) else 0) • w - wedge i (contr k w) := by sorry
