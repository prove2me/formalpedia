-- Prove2me | Theorems.hex_95.hex_48.Thm_GlobalTheory_TopExcess_sum_range_split
-- name    : GlobalTheory.TopExcess.sum_range_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:34:30.671783+00:00
-- url     : https://prove2.me/theorems/9548a440-34b4-560e-b2bb-fc68bd73840e
-- title:
--   Top Excess: sum range split
-- statement:
--   The Top Excess construction uses the sum range split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SumRangeSplit.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SumRangeSplit.lean#L16-L21

import Mathlib
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_6a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ScaleFamilySizeRelationsEventually
import Definitions.hex_53.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BTLeFiveQuarters
import Definitions.hex_d4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotMemTopPlaces
import Definitions.hex_87.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TopRowsParams
import Definitions.hex_3a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockRowsMemIcc
import Definitions.hex_09.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_YoungDiagramCardEqSumRowLenRange
import Definitions.hex_55.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SumRangeSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.BasicNotions Formalism.MainNotions.G Classical
open GlobalTheory GlobalTheory.TopExcess

theorem GlobalTheory.TopExcess.sum_range_split (f : ℕ → ℝ) (k M : ℕ) (hk : 2 ≤ k) :
    ∑ r ∈ Finset.range (k + M), f r =
      f 0 + ∑ r ∈ Finset.Ico 1 (k - 1), f r + f (k - 1) + ∑ r ∈ Finset.Ico k (k + M), f r := by sorry
