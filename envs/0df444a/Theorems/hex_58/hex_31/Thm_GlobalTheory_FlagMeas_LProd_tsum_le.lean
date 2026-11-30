-- Prove2me | Theorems.hex_58.hex_31.Thm_GlobalTheory_FlagMeas_LProd_tsum_le
-- name    : GlobalTheory.FlagMeas.LProd.tsum_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:20:35.846582+00:00
-- url     : https://prove2.me/theorems/58317d53-d39b-509e-824e-947f6d86a3bb
-- title:
--   LProd: tsum le
-- statement:
--   The LProd construction uses the tsum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NegLogProdLValEtaLeAndPos.lean#L31-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NegLogProdLValEtaLeAndPos.lean#L31-L57

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_33.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NegLogProdLValEtaLeAndPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.LProd

theorem GlobalTheory.FlagMeas.LProd.tsum_le (M : ℕ) (hM : 3 ≤ M) :
    (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ M) ≤ 1 + 2 / 2 ^ M := by sorry
