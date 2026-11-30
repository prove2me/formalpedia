-- Prove2me | Theorems.hex_da.hex_ce.Thm_GlobalTheory_HolDS_DerPt_hasDerivAt_det_of_one
-- name    : GlobalTheory.HolDS.DerPt.hasDerivAt_det_of_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:02:07.653081+00:00
-- url     : https://prove2.me/theorems/dace2ef8-cbd5-53c1-83c0-832cd63c8e0d
-- title:
--   Der Pt: has Deriv At det of one
-- statement:
--   The Der Pt construction uses the has Deriv At det of one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasDerivAtPhiCol.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasDerivAtPhiCol.lean#L22-L31

import Mathlib
import Definitions.hex_e4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InstSecondCountable
import Definitions.hex_a8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasDerivAtDetOfOne
import Definitions.hex_29.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasDerivAtPhiCol
import Theorems.hex_24.hex_69.Thm_GlobalTheory_DetDerivativeAtOne_hasDerivAt_det_of_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.HolDS Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.HolDS GlobalTheory.HolDS.DerPt
variable {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.HolDS.DerPt.hasDerivAt_det_of_one (A : ℝ → Matrix n n ℂ) (A' : Matrix n n ℂ) (h0 : A 0 = 1)
    (h : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) 0) :
    HasDerivAt (fun t => (A t).det) A'.trace 0 := by sorry
