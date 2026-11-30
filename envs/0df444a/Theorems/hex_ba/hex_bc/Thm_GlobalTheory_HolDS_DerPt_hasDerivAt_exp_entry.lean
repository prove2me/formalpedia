-- Prove2me | Theorems.hex_ba.hex_bc.Thm_GlobalTheory_HolDS_DerPt_hasDerivAt_exp_entry
-- name    : GlobalTheory.HolDS.DerPt.hasDerivAt_exp_entry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:02:01.362452+00:00
-- url     : https://prove2.me/theorems/babc5883-99f5-5b52-9114-38fccee5cfe7
-- title:
--   Der Pt: has Deriv At exp entry
-- statement:
--   The Der Pt construction uses the has Deriv At exp entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasDerivAtPhiCol.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasDerivAtPhiCol.lean#L15-L20

import Mathlib
import Definitions.hex_e4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InstSecondCountable
import Definitions.hex_a8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasDerivAtDetOfOne
import Definitions.hex_29.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasDerivAtPhiCol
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
open scoped Matrix.Norms.Operator

theorem GlobalTheory.HolDS.DerPt.hasDerivAt_exp_entry (X : Matrix n n ℂ) (i j : n) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • X)) i j) (X i j) 0 := by sorry
