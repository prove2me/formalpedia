-- Prove2me | Theorems.hex_8d.hex_71.Thm_GlobalTheory_TopExcess_sum_Ico_bounds
-- name    : GlobalTheory.TopExcess.sum_Ico_bounds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:34:29.385052+00:00
-- url     : https://prove2.me/theorems/8d719f2f-df2e-5dbb-bdd2-0e9283bc999b
-- title:
--   Top Excess: sum Ico bounds
-- statement:
--   The Top Excess construction uses the sum Ico bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SumRangeSplit.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SumRangeSplit.lean#L23-L31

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

theorem GlobalTheory.TopExcess.sum_Ico_bounds (f : ℕ → ℝ) (a b : ℕ) (lo hi : ℝ) (h : ∀ r, a ≤ r → r < b → lo ≤ f r ∧ f r ≤ hi) :
    ((b - a : ℕ) : ℝ) * lo ≤ ∑ r ∈ Finset.Ico a b, f r ∧ ∑ r ∈ Finset.Ico a b, f r ≤ ((b - a : ℕ) : ℝ) * hi := by sorry
