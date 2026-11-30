-- Prove2me | Theorems.hex_77.hex_b8.Thm_GlobalTheory_LvT_Nm_zero
-- name    : GlobalTheory.LvT.Nm_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:42:38.878269+00:00
-- url     : https://prove2.me/theorems/77b817b5-02c2-5484-ae5b-f5803c7c7b64
-- title:
--   Lv T: Nm zero
-- statement:
--   The Lv T construction uses the Nm zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/LevelChainSharpColumnValuationOwnChainIff.lean#L124-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/LevelChainSharpColumnValuationOwnChainIff.lean#L124-L125

import Mathlib
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Theorems.hex_e8.hex_37.Thm_Formalism_MainNotions_product_first_zeroth_parts_Nm_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
variable {D : D7} {u : D.what₂.Word} (X : Ch D u)

theorem GlobalTheory.LvT.Nm_zero (v : X.A.vT) : Nm X 0 v = X.A.Nm v := by sorry
