-- Prove2me | Theorems.hex_69.hex_bc.Thm_GlobalTheory_T_hasForm_neg_of_pair_bounds
-- name    : GlobalTheory.T.hasForm_neg_of_pair_bounds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:20:25.155143+00:00
-- url     : https://prove2.me/theorems/69bc9973-68f3-5252-a811-0febd1ebe27a
-- title:
--   T: has Form neg of pair bounds
-- statement:
--   The T construction uses the has Form neg of pair bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasFormNegOfPairBoundsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasFormNegOfPairBoundsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasFormNegOfPairBounds
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_6b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasFormNegOfPairBoundsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hasForm_neg_of_pair_bounds : GlobalTheory.RealLift.FormEx → ∀ (P Q R S : ℕ) (x : ℚ) (k k' : ℕ), P ≤ S → Q ≤ R → 0 < k → 0 < k' → x - Formalism.BasicNotions.TH.cPair S R = k → x + Formalism.BasicNotions.TH.cPair S R = k' → GlobalTheory.RealLift.HasForm P Q R S (-x) := by sorry
