-- Prove2me | Theorems.hex_d0.hex_12.Thm_GlobalTheory_LvT_TwSharp_weightSup_eq
-- name    : GlobalTheory.LvT.TwSharp.weightSup_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:44:34.107316+00:00
-- url     : https://prove2.me/theorems/d0124547-e9c6-59bf-9337-41263e5b983c
-- title:
--   Tw Sharp: weight Sup eq
-- statement:
--   The Tw Sharp construction uses the weight Sup eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TupleChainSharpColumnValuationOfTwisted.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TupleChainSharpColumnValuationOfTwisted.lean#L17-L20

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_60.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TupleChainSharpColumnValuationOfTwisted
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
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.TwSharp
variable {D : D7} {u : D.what₂.Word}

theorem GlobalTheory.LvT.TwSharp.weightSup_eq (X Y : Ch D u) (τ : D.what₂.Tau) : TauWeight X τ = TauWeight Y τ := by sorry
