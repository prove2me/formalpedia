-- Prove2me | Theorems.hex_b8.hex_67.Thm_GlobalTheory_FixBound_E_mul_le
-- name    : GlobalTheory.FixBound.E_mul_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:07:23.952393+00:00
-- url     : https://prove2.me/theorems/b8672bc0-3735-5c17-99c7-ecba0b92ec95
-- title:
--   Fix Bound: E mul le
-- statement:
--   The Fix Bound construction uses the E mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatProductFormula.lean#L112-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatProductFormula.lean#L112-L114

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

theorem GlobalTheory.FixBound.E_mul_le (G : HTGroup p) {g h : Gr G 1} {s t : ℝ} (hg : E G g ≤ s) (hh : E G h ≤ t) :
    E G (g * h) ≤ s * t := by sorry
