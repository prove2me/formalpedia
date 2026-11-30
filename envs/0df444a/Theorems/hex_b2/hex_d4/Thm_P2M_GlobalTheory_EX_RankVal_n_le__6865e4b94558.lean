-- Prove2me | Theorems.hex_b2.hex_d4.Thm_P2M_GlobalTheory_EX_RankVal_n_le__6865e4b94558
-- name    : P2M_GlobalTheory_EX_RankVal_n_le__6865e4b94558
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T08:01:39.198783+00:00
-- url     : https://prove2.me/theorems/b2d4eb20-3e11-580b-8da8-c810efe409f5
-- title:
--   P2 M Global Theory EX Rank Val n le  6865e4b94558: P2 M Global Theory EX Rank Val n le  6865e4b94558
-- statement:
--   The P2 M Global Theory EX Rank Val n le  6865e4b94558 construction uses the P2 M Global Theory EX Rank Val n le  6865e4b94558 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/PairRowIffQdRows.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/PairRowIffQdRows.lean#L58-L62

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_c3.hex_3e.Def_Development_AutomorphicArithmetic_WeightCongruences_ProdNegOneZpow
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab NumberField
open GlobalTheory.EX.RankVal
variable {s : Scale} {R : Ranks}

theorem P2M_GlobalTheory_EX_RankVal_n_le__6865e4b94558 (h : RankVal s R) : (R.n : ℝ) ≤ 2 * s.x ^ ((9 : ℝ) / 4) := by sorry

alias «GlobalTheory».«EX».«RankVal».«n_le'» := P2M_GlobalTheory_EX_RankVal_n_le__6865e4b94558
