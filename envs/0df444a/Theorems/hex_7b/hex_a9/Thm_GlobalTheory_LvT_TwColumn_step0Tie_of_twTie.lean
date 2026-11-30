-- Prove2me | Theorems.hex_7b.hex_a9.Thm_GlobalTheory_LvT_TwColumn_step0Tie_of_twTie
-- name    : GlobalTheory.LvT.TwColumn.step0Tie_of_twTie
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:44:32.393642+00:00
-- url     : https://prove2.me/theorems/7ba98afa-7c8b-5411-bf67-6e4d2e4299f3
-- title:
--   Tw Column: step0 Tie of tw Tie
-- statement:
--   The Tw Column construction uses the step0 Tie of tw Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelChainSharpColumnValuationOfPointKernelLiftL.lean#L57-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelChainSharpColumnValuationOfPointKernelLiftL.lean#L57-L63

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_07.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FormsStableOfTgtEq
import Definitions.hex_de.hex_76.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainUOperatorCommutationOfPointPairLaw
import Definitions.hex_4f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExtInOfValIn
import Definitions.hex_fb.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfStability
import Definitions.hex_60.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TupleChainSharpColumnValuationOfTwisted
import Definitions.hex_12.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WtBoundsOfNonneg
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.TwColumn
variable {D : D7} {u : D.what₂.Word}

theorem GlobalTheory.LvT.TwColumn.step0Tie_of_twTie (Tw : TwForms D) (μ : D.what₂.Tup) (h : TwTie Tw u μ) (hU : UComm (own D u)) :
    Step0Tie Tw u μ := by sorry
