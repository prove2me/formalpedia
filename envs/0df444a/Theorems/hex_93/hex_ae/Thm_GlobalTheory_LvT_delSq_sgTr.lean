-- Prove2me | Theorems.hex_93.hex_ae.Thm_GlobalTheory_LvT_delSq_sgTr
-- name    : GlobalTheory.LvT.delSq_sgTr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:55:40.934127+00:00
-- url     : https://prove2.me/theorems/93aee401-3e70-525c-a3c2-278a3f21685a
-- title:
--   Lv T: del Sq sg Tr
-- statement:
--   The Lv T construction uses the del Sq sg Tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ExistsBranchingCoordinatesIff.lean#L96-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ExistsBranchingCoordinatesIff.lean#L96-L99

import Mathlib
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Definitions.hex_74.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsBranchingCoordinatesIff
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
variable {D : D7} {u : D.what₂.Word}
variable {X : Ch D u}

theorem GlobalTheory.LvT.delSq_sgTr (X : Ch D u) (R : Type) [CommRing R] (τ : D.what₂.Tau) :
    delSq R _ (sgTr X τ) = delSq R _ (X.fm.sg τ) := by sorry
