-- Prove2me | Theorems.hex_4a.hex_e7.Thm_GlobalTheory_ColPeriod_chainWeights
-- name    : GlobalTheory.ColPeriod.chainWeights
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:22:59.585047+00:00
-- url     : https://prove2.me/theorems/4ae79905-dc2a-5205-a59e-3239f4fd9d9b
-- title:
--   Col Period: chain Weights
-- statement:
--   The Col Period construction uses the chain Weights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SubHalfRankInt.lean#L17-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SubHalfRankInt.lean#L17-L69

import Mathlib
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetOpIntegral
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_f5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SubHalfRankInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ColPeriod
open Formalism.L2.Col Formalism.BasicNotions Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint (WtCompat)

theorem GlobalTheory.ColPeriod.chainWeights : ChainWeights := by sorry
