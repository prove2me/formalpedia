-- Prove2me | Theorems.hex_8c.hex_81.Thm_GlobalTheory_FixBound_mulMap_inclK
-- name    : GlobalTheory.FixBound.mulMap_inclK
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:07:22.667984+00:00
-- url     : https://prove2.me/theorems/8c817e43-8a9e-5371-9ff6-0fcdedc5ed2d
-- title:
--   Fix Bound: mul Map incl K
-- statement:
--   The Fix Bound construction uses the mul Map incl K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatProductFormula.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatProductFormula.lean#L58-L61

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_9e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatProductFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.FixBound
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.FixBound.mulMap_inclK (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (a : K) :
    mulMap K (inclK p K 1 a) = (a : PadicAlgCl p) := by sorry
