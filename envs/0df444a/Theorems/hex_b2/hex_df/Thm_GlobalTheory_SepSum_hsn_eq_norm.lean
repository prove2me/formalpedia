-- Prove2me | Theorems.hex_b2.hex_df.Thm_GlobalTheory_SepSum_hsn_eq_norm
-- name    : GlobalTheory.SepSum.hsn_eq_norm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:07:28.011586+00:00
-- url     : https://prove2.me/theorems/b2dfed38-db95-5e4f-bbff-e51702323357
-- title:
--   Sep Sum: hsn eq norm
-- statement:
--   The Sep Sum construction uses the hsn eq norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumProductWeightsLeOfSeparatedGeometricMean.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumProductWeightsLeOfSeparatedGeometricMean.lean#L11-L14

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_d7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PackingGeometricMeanSeparated
import Definitions.hex_c1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumProductWeightsLeOfSeparatedGeometricMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SepPer Finset
open GlobalTheory GlobalTheory.SepSum
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

theorem GlobalTheory.SepSum.hsn_eq_norm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : hsn X = ‖X‖ := by sorry
