-- Prove2me | Theorems.hex_55.hex_db.Thm_GlobalTheory_SympFlatChange_isUnit_im_det
-- name    : GlobalTheory.SympFlatChange.isUnit_im_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:18:53.976402+00:00
-- url     : https://prove2.me/theorems/55db3588-861e-510a-a1a0-8ebd70fc7723
-- title:
--   Symp Flat Change: is Unit im det
-- statement:
--   The Symp Flat Change construction uses the is Unit im det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatCoordsSymplecticPullbackForm.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatCoordsSymplecticPullbackForm.lean#L83-L85

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_38.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransformStatement
import Definitions.hex_f3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoordsSymplecticPullbackForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SympFlatChange

theorem GlobalTheory.SympFlatChange.isUnit_im_det {g : ℕ} {σ : Matrix (Fin g) (Fin g) ℂ} (h : IsSiegel σ) :
    IsUnit (σ.map Complex.im).det := by sorry
