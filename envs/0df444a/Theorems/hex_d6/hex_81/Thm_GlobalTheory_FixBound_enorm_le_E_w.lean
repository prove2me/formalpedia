-- Prove2me | Theorems.hex_d6.hex_81.Thm_GlobalTheory_FixBound_enorm_le_E_w
-- name    : GlobalTheory.FixBound.enorm_le_E_w
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:07:35.058975+00:00
-- url     : https://prove2.me/theorems/d6810efe-d2e1-523d-8d43-888c90802d5a
-- title:
--   Fix Bound: enorm le E w
-- statement:
--   The Fix Bound construction uses the enorm le E w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatProductFormula.lean#L181-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RatProductFormula.lean#L181-L185

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_9e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatProductFormula
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem GlobalTheory.FixBound.enorm_le_E_w (G : HTGroup p) (g : Gr G 1) (w : Fin G.m) :
    enorm ((g.2 w : Matrix (Fin G.n) (Fin G.n) (KQ p (G.Fw w) 1)).map (mulMap (G.Fw w))) ≤ E G g := by sorry
