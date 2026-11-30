-- Prove2me | Theorems.hex_82.hex_29.Thm_GlobalTheory_RegularisedMaxTwo_smoothAbs_bounds
-- name    : GlobalTheory.RegularisedMaxTwo.smoothAbs_bounds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:58:18.383142+00:00
-- url     : https://prove2.me/theorems/82299140-864c-5097-a6b9-66654ba35da4
-- title:
--   Regularised Max Two: smooth Abs bounds
-- statement:
--   The Regularised Max Two construction uses the smooth Abs bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothAbsOfLeAbs.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothAbsOfLeAbs.lean#L16-L27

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

theorem GlobalTheory.RegularisedMaxTwo.smoothAbs_bounds {η : ℝ} (hη : 0 < η) (x : ℝ) :
    |x| ≤ smoothAbs η x ∧ smoothAbs η x ≤ |x| + 2 * η := by sorry
