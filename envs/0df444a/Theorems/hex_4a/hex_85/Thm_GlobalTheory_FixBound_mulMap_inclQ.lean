-- Prove2me | Theorems.hex_4a.hex_85.Thm_GlobalTheory_FixBound_mulMap_inclQ
-- name    : GlobalTheory.FixBound.mulMap_inclQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:07:22.954543+00:00
-- url     : https://prove2.me/theorems/4a85bb13-8a89-50ae-aead-d24c2b8b51ac
-- title:
--   Fix Bound: mul Map incl Q
-- statement:
--   The Fix Bound construction uses the mul Map incl Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatProductFormula.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatProductFormula.lean#L63-L66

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

theorem GlobalTheory.FixBound.mulMap_inclQ (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (b : Qr p 1) :
    mulMap K (inclQ p K 1 b) = (b : PadicAlgCl p) := by sorry
