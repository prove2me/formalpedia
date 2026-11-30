-- Prove2me | Theorems.hex_bc.hex_a3.Thm_GlobalTheory_TorsionForm_FrameContr_sgn_insert_of_not_lt
-- name    : GlobalTheory.TorsionForm.FrameContr.sgn_insert_of_not_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:31:16.353456+00:00
-- url     : https://prove2.me/theorems/bca3ce9d-7186-5847-8ecc-50d02ac05f31
-- title:
--   Frame Contr: sgn insert of not lt
-- statement:
--   The Frame Contr construction uses the sgn insert of not lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameMapContraction.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameMapContraction.lean#L26-L31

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

theorem GlobalTheory.TorsionForm.FrameContr.sgn_insert_of_not_lt {k i : Fin m} {S : Finset (Fin m)} (h : ¬ k < i) :
    sgn i (insert k S) = sgn i S := by sorry
