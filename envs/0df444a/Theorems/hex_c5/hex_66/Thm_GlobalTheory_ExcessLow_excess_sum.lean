-- Prove2me | Theorems.hex_c5.hex_66.Thm_GlobalTheory_ExcessLow_excess_sum
-- name    : GlobalTheory.ExcessLow.excess_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:22:51.828919+00:00
-- url     : https://prove2.me/theorems/c56686ed-b4a2-5441-b279-d7a9894168b7
-- title:
--   Excess Low: excess sum
-- statement:
--   The Excess Low construction uses the excess sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExcessMemIcc.lean#L14-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExcessMemIcc.lean#L14-L49

import Mathlib
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_6a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ScaleFamilySizeRelationsEventually
import Definitions.hex_53.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BTLeFiveQuarters
import Definitions.hex_d4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotMemTopPlaces
import Definitions.hex_3a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockRowsMemIcc
import Definitions.hex_09.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_YoungDiagramCardEqSumRowLenRange
import Definitions.hex_25.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExcessMemIcc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.BasicNotions Formalism.MainNotions.G Classical
open GlobalTheory GlobalTheory.ExcessLow

theorem GlobalTheory.ExcessLow.excess_sum (f : ℕ → ℝ) (k M : ℕ) (w N S η W : ℝ) (hk : 2 ≤ k) (hN1 : 1 ≤ N) (hS : 0 ≤ S)
    (hlong : ∀ r < k, w - N - 1 / 2 < f r ∧ f r < w + (if r = 0 then 3 * S else S))
    (hblock : ∀ r, k ≤ r → r < k + M → 0 ≤ f r ∧ f r ≤ η)
    (hkN : (k : ℝ) * N ≤ S / 4) (hkS : (k : ℝ) * S ≤ W) (hM : (M : ℝ) * η ≤ W) (hW : W ≤ w) :
    0 ≤ ∑ r ∈ Finset.range (k + M), f r - ((k : ℝ) - 1) * w ∧
      ∑ r ∈ Finset.range (k + M), f r - ((k : ℝ) - 1) * w ≤ 4 * w := by sorry
