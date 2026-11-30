-- Prove2me | Theorems.hex_8d.hex_61.Thm_GlobalTheory_RegularisedMaxTwo_regMaxTwo_convexOn
-- name    : GlobalTheory.RegularisedMaxTwo.regMaxTwo_convexOn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:58:38.422168+00:00
-- url     : https://prove2.me/theorems/8d61a732-1dfe-5a03-a5df-ced69730755a
-- title:
--   Regularised Max Two: reg Max Two convex On
-- statement:
--   The Regularised Max Two construction uses the reg Max Two convex On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothAbsOfLeAbs.lean#L59-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothAbsOfLeAbs.lean#L59-L72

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

theorem GlobalTheory.RegularisedMaxTwo.regMaxTwo_convexOn {η : ℝ} (hη : 0 < η) : ConvexOn ℝ Set.univ (regMaxTwo η) := by sorry
