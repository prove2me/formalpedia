-- Prove2me | Theorems.hex_50.hex_10.Thm_Formalism_MainNotions_ColumnSystems_Pf_pair_sum
-- name    : Formalism.MainNotions.ColumnSystems.Pf.pair_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:55:03.511306+00:00
-- url     : https://prove2.me/theorems/5010b44b-04c5-5230-95d6-7ec92020fd84
-- title:
--   Pf: pair sum
-- statement:
--   The Pf construction uses the pair sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ThresholdStandardLarge.lean#L32-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ThresholdStandardLarge.lean#L32-L75

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
open Classical

theorem Formalism.MainNotions.ColumnSystems.Pf.pair_sum (hCD : ChainDimAt) (hNB : NumBranchAt) {s : ℕ} (r A : ℕ) (Ai Ci : Fin s → ℕ) :
    ∑ x ∈ (pairSet_finite hCD r A Ai Ci).toFinset, wdim x.2 = (dimMM (r + 1) (A : ℤ) Ai Ci : ℚ) := by sorry
