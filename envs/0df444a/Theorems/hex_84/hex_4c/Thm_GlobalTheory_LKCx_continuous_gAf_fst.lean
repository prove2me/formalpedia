-- Prove2me | Theorems.hex_84.hex_4c.Thm_GlobalTheory_LKCx_continuous_gAf_fst
-- name    : GlobalTheory.LKCx.continuous_gAf_fst
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:22:50.715236+00:00
-- url     : https://prove2.me/theorems/844c4b8f-a0e5-5a3f-9cf1-3842adae3b43
-- title:
--   LKCx: continuous g Af fst
-- statement:
--   The LKCx construction uses the continuous g Af fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalCharacterIdealPowers.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalCharacterIdealPowers.lean#L12-L16

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_67.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalCharacterIdealPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKCx
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.LKCx.continuous_gAf_fst (G : HTGroup p) :
    @Continuous G.GAf (AfP p ⊗[ℚ] G.C) _ (moduleTopology (AfP p) (AfP p ⊗[ℚ] G.C))
      (fun g => (((g : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ).1 : (AfP p ⊗[ℚ] G.C)ˣ) : AfP p ⊗[ℚ] G.C)) := by sorry
