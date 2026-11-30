-- Prove2me | Theorems.hex_9b.hex_ec.Thm_GlobalTheory_RegularisedMaxTwo_smoothAbs_lip
-- name    : GlobalTheory.RegularisedMaxTwo.smoothAbs_lip
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:58:27.463913+00:00
-- url     : https://prove2.me/theorems/9bec3f3e-3682-4dcc-93e6-237656d7059f
-- title:
--   Regularised Max Two: smooth Abs lip
-- statement:
--   The Regularised Max Two construction uses the smooth Abs lip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothAbsOfLeAbs.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothAbsOfLeAbs.lean#L29-L36

import Mathlib
import Definitions.hex_bd.hex_d9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_RegMaxA
import Definitions.hex_f0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAbsOfLeAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.RegularisedMaxTwo
open ReciprocityTheory.L2DbarEstimates.Y
noncomputable section

theorem GlobalTheory.RegularisedMaxTwo.smoothAbs_lip {η : ℝ} (hη : 0 < η) (s t : ℝ) :
    |smoothAbs η s - smoothAbs η t| ≤ |s - t| := by sorry
